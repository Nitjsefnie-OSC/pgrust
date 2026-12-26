//! join.side: the payload columns of a hash build that ANALYZE found NULL in nearly every row lie outside its records, in one
//! image a row that has any of them (a LEFT join's price table: five multipliers set in one row of a hundred). The record
//! keeps one word for all of them: the image's distance, as any by-reference payload's, NULL when they all are. So the
//! merge, a growth, a spill and the lay-out move it as they move every fixed image (`DESC`: its bytes) and know nothing of it.
//! Image: [NULL bits, bit j the j-th such column | their words].
//! A build of several keys only (a one-word key's dense forms copy the payload words into their slots), of one pipeline, whose
//! records no drain reads and no strategy packs or extends.
use gravity_decompose::graph::Source;
use gravity_decompose::Op;
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{ConvOp, IntBinOp, IntCond, Type, Value};
use types_nodes::primnodes::{INNER_VAR, OUTER_VAR};

use crate::graph::Gx;
use crate::ops::hashjoin::build_side::Shape;
use crate::ops::hashjoin::layout::LINK_NULLS;

/// The least NULL share (thousandths) of a column kept outside the records: at nine in ten the images of the rest, a word
/// wider than the columns, still take less than a word a record.
const NULLS_MIN: u32 = 900;

/// What a record without an image reads its columns from: every word 0, every NULL bit clear (`Side::null` sets them).
static NONE: [u64; 1 + LINK_NULLS] = [0; 1 + LINK_NULLS];

/// The payload columns (bit i: `payload[i]`) of build pipeline `k` that are plain columns of its scanned table, NULL in
/// nearly every row; 0 where fewer than two are.
pub(crate) fn candidates(gx: &Gx<'_, '_>, k: usize, payload: &[i16]) -> u64 {
    let p = &gx.pipelines()[k];
    let Source::Range { relid, .. } = &p.source else { return 0 };
    let mut projects = p.ops.iter().filter_map(|op| if let Op::Project(l) = op { Some(l) } else { None });
    let (list, more) = (projects.next(), projects.next().is_some());
    if more || payload.len() > LINK_NULLS || p.ops[..p.ops.len().saturating_sub(1)].iter().any(|op| !matches!(op, Op::Project(_) | Op::Filter(_))) {
        return 0;
    }
    let column = |a: i16| match list {
        None => Some(a),
        Some(l) => {
            let e = l.iter().nth(a as usize - 1)?;
            let v = e.as_target_entry().map_or(e, |te| te.expr).as_var()?;
            (v.varattno > 0 && v.varno != INNER_VAR && v.varno != OUTER_VAR).then_some(v.varattno)
        }
    };
    let set = payload.iter().enumerate().filter(|&(_, &a)| column(a).and_then(|c| gx.facts.att_nulls(*relid, c)).is_some_and(|n| n >= NULLS_MIN));
    let m = set.fold(0u64, |m, (i, _)| m | 1 << i);
    if m.count_ones() >= 2 { m } else { 0 }
}

/// The bytes of an image of `n` columns.
pub(crate) fn bytes(n: u32) -> u32 {
    8 * (1 + n)
}

/// A record's image as its readers hold it: its address, or `NONE`'s, and its NULL bits, all set where it has none.
#[derive(Clone, Copy)]
pub(crate) struct Side {
    at: Value,
    null: Value,
}

/// The image of record `r` (`Ptr`) with link word `link` in the region at `base` (`I64`); `None` for a build without any.
pub(crate) fn of(b: &mut FunctionBuilder<'_>, sh: &Shape, base: Value, r: Value, link: Value) -> Option<Side> {
    let s = sh.side_col()?;
    let w = b.load(Type::I64, r, sh.word_off(s));
    let (sixty3, zero) = (b.iconst(Type::I64, 63), b.iconst(Type::I64, 0));
    // the record's NULL bit for the image, smeared over a word
    let up = b.iconst(Type::I64, 63 - (LINK_NULLS + s) as i64);
    let top = b.int_bin(IntBinOp::Shl, link, up);
    let none = b.int_bin(IntBinOp::Sshr, top, sixty3);
    let missing = b.icmp(IntCond::Ne, none, zero);
    let (at, empty) = (b.int_bin(IntBinOp::Add, w, base), b.iconst(Type::I64, NONE.as_ptr() as i64));
    let at = b.select(missing, empty, at);
    let at = b.conv(ConvOp::IntToPtr, Type::Ptr, at);
    let bits = b.load(Type::I64, at, 0);
    Some(Side { at, null: b.int_bin(IntBinOp::Or, bits, none) })
}

impl Side {
    /// The image's `j`-th column: its word and its NULL bit (`I64`, 0 or 1).
    pub(crate) fn column(&self, b: &mut FunctionBuilder<'_>, j: usize) -> (Value, Value) {
        let w = b.load(Type::I64, self.at, 8 * (1 + j as i32));
        let (s, one) = (b.iconst(Type::I64, j as i64), b.iconst(Type::I64, 1));
        let bits = b.int_bin(IntBinOp::Ushr, self.null, s);
        (w, b.int_bin(IntBinOp::And, bits, one))
    }
}
