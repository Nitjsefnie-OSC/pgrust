//! Road `agg.same_key`: a row whose keys are the words of the row before it folds into that row's record, with no key
//! image, hash or probe. Rows of one group often come together (a table filled file by file or in the order of time), and
//! with many keys the image and its hash cost more than the fold.
//!
//! The end's state keeps the last row's record (0: none), a credit, the keys' NULL flags and their datum words. Between two
//! rows of a window nothing but the rows' own upserts touches the table, and each upsert names the record anew; the window's
//! end forgets it. Equal words are equal keys of any by-value type (a float's -0 beside 0 takes the probe); a by-reference
//! key's word is an address, whose bytes change: no road. A row that differs costs a credit, one that agrees gives two: with
//! none left the claim's table compares no more.
//!
//! Registers: road `agg.same_key` (`SAME_KEY`), read by hashagg.rs `end_of`.
use gravity_decompose::ops::shared::agg::GroupForm;
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{Block, ConvOp, IntBinOp, IntCond, Type, Value};
use gravity_program::Rep;
use mcx::{GrowIn, PgVec};

use crate::frame::env::Env;
use crate::frame::px::Px;
use crate::ops::agg::hashagg::GroupRec;
use crate::rep::CellRef;
use crate::table::rec::KeyVal;

crate::strategies! {
    /// A row with the keys of the one before it folds into its record without a probe.
    SAME_KEY = 169, "agg.same_key", Keyed;
}

pub(crate) const ROWS: crate::ops::Table = crate::ops::Table { strategies: &[(SAME_KEY, &())], ..crate::ops::NONE };

const REC: i32 = 0;
const CREDIT: i32 = 8;
const NULLS: i32 = 16;
const KEYS: i32 = 24;
/// The rows that may differ from the one before them in a table where none agrees.
const FIRST_CREDIT: i64 = 1024;
const GAIN: i64 = 2;

/// The last row's words in the end's state, from byte `off` on.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Same {
    off: i32,
    nkeys: u32,
}

/// The road for `rec`'s end, which has no front, run carry, admission or split; `off`: the end's state bytes before it.
pub(crate) fn plan(px: &Px<'_, '_>, rec: &GroupRec<'_, '_>, off: u32) -> Option<Same> {
    let g = rec.g;
    if !px.strategies.has(SAME_KEY) || !crate::face::source::on(crate::admit::refusal::Variant::Strategy(SAME_KEY)) {
        return None;
    }
    let words = !g.keys.is_empty() && g.keys.len() <= 64 && rec.tfs.iter().all(|tf| tf.byval && tf.user == 0);
    let whole = rec.pair_filter.is_none() && rec.key_filters.is_empty() && rec.layout.partition_keys() == rec.layout.nkeys();
    (words && whole && matches!(g.form, GroupForm::Hashed | GroupForm::Sorted) && g.two_pass.is_none()).then_some(Same { off: off as i32, nkeys: g.keys.len() as u32 })
}

/// A row's keys as the road compares them: the datum words, their NULL flags one bit each.
pub(crate) struct Words<'e> {
    words: PgVec<'e, Value>,
    nulls: Option<Value>,
}

#[cfg(test)]
impl<'e> Words<'e> {
    pub(crate) fn of(words: PgVec<'e, Value>, nulls: Option<Value>) -> Self {
        Words { words, nulls }
    }
}

impl Same {
    #[cfg(test)]
    pub(crate) fn of(off: u32, nkeys: u32) -> Self {
        Same { off: off as i32, nkeys }
    }

    pub(crate) fn state_bytes(&self) -> u32 {
        KEYS as u32 + 8 * self.nkeys
    }

    fn at(&self, b: &mut FunctionBuilder<'_>, env: &Env) -> Value {
        let st = env.state.expect("the end's state slot is laid before its open");
        b.ptr_add(st, env.zero, 1, self.off)
    }

    pub(crate) fn open(&self, b: &mut FunctionBuilder<'_>, env: &Env) {
        let (at, credit) = (self.at(b, env), b.iconst(Type::I64, FIRST_CREDIT));
        b.store(at, REC, env.zero);
        b.store(at, CREDIT, credit);
    }

    pub(crate) fn forget(&self, b: &mut FunctionBuilder<'_>, env: &Env) {
        let at = self.at(b, env);
        b.store(at, REC, env.zero);
    }

    /// The row's keys as words; `None`: a key's cell is no datum word (a dictionary's code, a packed numeric).
    pub(crate) fn words<'e>(&self, b: &mut FunctionBuilder<'_>, env: &mut Env<'e, '_>, node: i32, keys: &[KeyVal]) -> Option<Words<'e>> {
        let mut words = mcx::reserved_in(keys.len(), env.mcx);
        let (mut nulls, mut seen): (Option<Value>, PgVec<'_, Value>) = (None, PgVec::new_in(env.mcx));
        if !keys.iter().all(|(cell, ..)| matches!(cell.rep, Rep::Word { .. })) {
            return None;
        }
        for (cell, val, null) in keys {
            let Rep::Word { bytes } = cell.rep else { return None };
            let mut cx = env.lx(b, node);
            let (w, _) = crate::rep::datum_word(&mut cx, CellRef { cell, val: *val, null: *null }, bytes);
            words.push_in(w);
            // the columns of one outer join's missing row share their flag
            if let Some(n) = null.filter(|n| !seen.contains(n)) {
                let bit = b.conv(ConvOp::Zext, Type::I64, n);
                let k = b.iconst(Type::I64, seen.len() as i64);
                let bit = if seen.is_empty() { bit } else { b.int_bin(IntBinOp::Shl, bit, k) };
                nulls = Some(nulls.map_or(bit, |f| b.int_bin(IntBinOp::Or, f, bit)));
                seen.push_in(n);
            }
        }
        Some(Words { words, nulls })
    }

    /// `(l_hot, l_cold)`, the builder left in no block: `l_hot(record, false)` (`TableMech::probe`'s) takes a row with the last one's keys.
    pub(crate) fn probe(&self, b: &mut FunctionBuilder<'_>, env: &Env, w: &Words<'_>) -> (Block, Block) {
        let (l_try, l_same, l_hot, l_cold) = (b.create_block(&[]), b.create_block(&[]), b.create_block(&[Type::Ptr, Type::Bool]), b.create_block(&[]));
        let at = self.at(b, env);
        let rec = b.load(Type::I64, at, REC);
        let none = b.icmp(IntCond::Eq, rec, env.zero);
        b.cond_br(none, (l_cold, &[]), (l_try, &[]));
        b.switch_to(l_try);
        let mut diff: Option<Value> = None;
        for (off, &v) in w.nulls.iter().map(|v| (NULLS, v)).chain(w.words.iter().enumerate().map(|(i, v)| (KEYS + 8 * i as i32, v))) {
            let last = b.load(Type::I64, at, off);
            let x = b.int_bin(IntBinOp::Xor, last, v);
            diff = Some(diff.map_or(x, |d| b.int_bin(IntBinOp::Or, d, x)));
        }
        let same = b.icmp(IntCond::Eq, diff.unwrap_or(env.zero), env.zero);
        b.cond_br(same, (l_same, &[]), (l_cold, &[]));
        b.switch_to(l_same);
        let (credit, gain) = (b.load(Type::I64, at, CREDIT), b.iconst(Type::I64, GAIN));
        let credit = b.int_bin(IntBinOp::Add, credit, gain);
        b.store(at, CREDIT, credit);
        let (rec, no) = (b.conv(ConvOp::IntToPtr, Type::Ptr, rec), b.bconst(false));
        b.br(l_hot, &[rec, no]);
        (l_hot, l_cold)
    }

    /// The row's record `rec` is the last one's from here on, while the claim has credit.
    pub(crate) fn keep(&self, b: &mut FunctionBuilder<'_>, env: &Env, w: &Words<'_>, rec: Value) {
        let (l_keep, l_none, l_out) = (b.create_block(&[]), b.create_block(&[]), b.create_block(&[]));
        let at = self.at(b, env);
        let credit = b.load(Type::I64, at, CREDIT);
        let some = b.icmp(IntCond::Sgt, credit, env.zero);
        b.cond_br(some, (l_keep, &[]), (l_none, &[]));
        b.switch_to(l_none);
        b.store(at, REC, env.zero);
        b.br(l_out, &[]);
        b.switch_to(l_keep);
        let credit = b.int_bin(IntBinOp::Sub, credit, env.one);
        b.store(at, CREDIT, credit);
        b.store(at, REC, rec);
        if let Some(n) = w.nulls {
            b.store(at, NULLS, n);
        }
        for (i, &v) in w.words.iter().enumerate() {
            b.store(at, KEYS + 8 * i as i32, v);
        }
        b.br(l_out, &[]);
        b.switch_to(l_out);
    }
}

#[cfg(test)]
mod tests {
    use crate::ops::agg::testkit::{fold_same, want, Case};
    use crate::table::bypass::HASHED;

    /// Runs cut by a window's end; a NULL beside its key's own value (the flag alone differs); a table that empties itself
    /// into its partitions between two windows with a run open (its last record is forgotten there); keys that never repeat
    /// (the credit runs out).
    #[test]
    fn a_row_with_the_last_ones_key_steps_its_record_and_no_other() {
        let cases: [(i64, i64, fn(i64) -> i64, bool, i64, bool); 5] = [
            (5_000, 100, |i| (i / 7) % 13, false, 0, false),
            (5_000, 100, |i| (i / 7) % 13, true, 5, false),
            (5_000, 100, |i| i % 37, true, 3, false),
            (450_000, 4096, |i| (i / 3) % 150_000, false, 0, true),
            (300_000, 4096, |i| i % 150_000, false, 0, true),
        ];
        for (n, win, key, code, null, bypass) in cases {
            let (got, bypassed) = fold_same(Case { n, win, key, table: &HASHED, run: None, runs: None, code, null, dense: None });
            assert_eq!(got, want(n, key, null), "{n} rows, null {null}");
            assert_eq!(bypassed, bypass, "{n} rows: the bypass");
        }
    }
}
