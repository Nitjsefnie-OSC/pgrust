//! A bulk INSERT's entries of its plain indexes, held back and put in many at a time in each index's order
//! (`nbtree::btinsert_batch`): a leaf is found once for every entry that falls on it, where an entry a row finds its own.
//! Only an index whose entries nothing can miss before the statement's end: a btree over by-value columns, in a statement
//! whose rows call nothing that could read the table (`WritePlan::defer`, no BEFORE ROW trigger, no CHECK). The entries go
//! in when `ROOM` is full and at the statement's end, before any AFTER trigger (`trigger_stmt::put_later`). One unique
//! index of a relation is held back too: its conflicts are found as its entries go in, the first row's is reported, and a
//! later row's error waits for it (`trigger_stmt::earlier_conflict`).
use std::cell::RefCell;
use std::rc::Rc;

use datum::Datum;
use types_error::PgResult;
use types_rel::Relation;
use types_relscan::IndexAmKind;
use types_storage::lock::{NoLock, RowExclusiveLock};
use types_tuple::itemptr::{ItemPointerData, ItemPointerGetBlockNumber, ItemPointerGetOffsetNumber};

use crate::ops::modifytable::trigger_stmt::{later, Held};
use crate::scratch::NodeScratch;

/// Words an index holds back at most: 4 MiB.
const ROOM: usize = 1 << 19;
/// The entries held at most: as many rows as the last word counts for a unique index, less those rows_later.rs brings after.
const ROWS: usize = (1 << 17) - 1024;
/// The most columns of an index held back whose NULLs the last word has bits for; more take part only as NOT NULL columns.
const NULLS: usize = 4;
/// The most columns of an index held back.
const COLUMNS: usize = 12;
const SIGN: u64 = 1 << 63;
const INDOPTION_DESC: i16 = 1;
const INDOPTION_NULLS_FIRST: i16 = 2;

/// One index's entries: a word a column, its unsigned order the index's (any order inserts right, this one fast), then
/// (from the top) a unique index's row by its place among those held, the heap TID in 32 and 11 bits, a bit a NULL column.
pub(crate) struct Later {
    heap: types_core::Oid,
    index: types_core::Oid,
    /// What a column's datum is XORed with, and a NULL's word.
    columns: Vec<(u64, u64)>,
    /// A unique index's float columns (their datum's bytes, 0 another type), and whether one brought a zero or a NaN whose
    /// bits are not its value's usual ones: equal keys then sort by value, else by their bits.
    floats: Vec<u8>,
    odd: bool,
    words: Vec<u64>,
    unique: bool,
    /// The last entries, whose rows are not in the heap yet (rows_later.rs).
    waiting: usize,
}

impl Later {
    /// The holder of `index`'s entries, filed for the statement's end; `None`: this index takes each entry as it comes, as a
    /// unique one does unless `unique`.
    pub(crate) fn hold(heap: &Relation<'_>, index: &Relation<'_>, unique: bool) -> Option<Rc<RefCell<Later>>> {
        let form = index.rd_index.as_ref()?;
        let n = form.indnatts as usize;
        let plain = IndexAmKind::from_relam(index.rd_rel.relam) == IndexAmKind::Btree && (!form.indisunique || unique && form.indimmediate && !form.indnullsnotdistinct) && !form.indisexclusion && !form.has_indpred && form.indexprs_src.is_none();
        let whole = || form.indkey.iter().take(n).all(|&a| heap.rd_att.attr(a as usize - 1).attnotnull);
        if !plain || n > COLUMNS || n != form.indnkeyatts as usize || !(0..n).all(|c| index.rd_att.compact_attr(c).attbyval) || n > NULLS && !whole() {
            return None;
        }
        let columns = index.rd_indoption.iter().take(n).map(|&o| (if o & INDOPTION_DESC != 0 { !SIGN } else { SIGN }, if o & INDOPTION_NULLS_FIRST != 0 { 0 } else { u64::MAX })).collect(); // alloc: Exec
        let float = |&t: &types_core::Oid| match t {
            types_core::catalog::FLOAT4OID => 4,
            types_core::catalog::FLOAT8OID => 8,
            _ => 0,
        };
        let floats: Vec<u8> = index.rd_opcintype.iter().take(if form.indisunique { n } else { 0 }).map(float).collect(); // alloc: Exec
        let floats = if floats.iter().all(|&f| f == 0) { Vec::new() } else { floats }; // alloc: Exec
        let l = Rc::new(RefCell::new(Later { heap: heap.rd_id, index: index.rd_id, columns, floats, odd: false, words: Vec::new(), unique: form.indisunique, waiting: 0 })); // alloc: Exec
        later(Held::Entries(Rc::clone(&l))).then_some(l)
    }

    pub(crate) fn is_unique(&self) -> bool {
        self.unique
    }

    fn len(&self) -> usize {
        self.words.len() / (self.columns.len() + 1)
    }

    pub(crate) fn is_full(&self) -> bool {
        self.words.len() + self.columns.len() >= ROOM || self.len() >= ROWS
    }

    /// One entry, without a TID for a row still to be placed; `true`: the holder is full and every row is in the heap.
    pub(crate) fn push(&mut self, keys: &[Datum], nulls: &[bool], tid: Option<&ItemPointerData>) -> bool {
        let row = if self.unique { self.len() as u64 } else { 0 };
        let mut last = row << 47 | tid.map_or(0, place);
        for (c, &(flip, null)) in self.columns.iter().enumerate() {
            last |= (nulls[c] as u64) << c;
            self.words.push(if nulls[c] { null } else { keys[c].as_u64() ^ flip }); // alloc: Exec
        }
        self.words.push(last); // alloc: Exec
        self.odd |= self.floats.iter().enumerate().any(|(c, &f)| !nulls[c] && usual(f, keys[c].as_u64()) != keys[c].as_u64());
        self.waiting += tid.is_none() as usize;
        tid.is_some() && self.is_full()
    }

    /// The places of the rows waiting, in their order; none: they are not to be had, and their entries go.
    pub(crate) fn place(&mut self, rows: impl ExactSizeIterator<Item = ItemPointerData>) {
        let (n, waiting) = (self.columns.len() + 1, core::mem::take(&mut self.waiting));
        let first = self.len() - waiting;
        if rows.len() == 0 {
            return self.words.truncate(first * n);
        }
        debug_assert_eq!(rows.len(), waiting);
        self.words[first * n..].iter_mut().skip(n - 1).step_by(n).zip(rows).for_each(|(w, t)| *w |= place(&t));
    }

    /// Every entry held into its index.
    pub(crate) fn put(&mut self, heap: &Relation<'static>, index: &Relation<'static>) -> PgResult<()> {
        let n = self.columns.len();
        debug_assert_eq!(self.waiting, 0);
        let odd = core::mem::take(&mut self.odd);
        macro_rules! sorted {
            ($($w:literal)*) => { match n + 1 { $($w if odd => sort_by_value::<$w>(&mut self.words, &self.columns, &self.floats), $w => sort::<$w>(&mut self.words),)* _ => unreachable!("COLUMNS") } };
        }
        sorted!(2 3 4 5 6 7 8 9 10 11 12 13);
        let scratch = NodeScratch::new("GravityIndexLater");
        // the holder is empty from here on, an error's too
        let (words, columns) = (core::mem::take(&mut self.words), &self.columns);
        let row = |i: usize| words[i * (n + 1) + n] >> 47;
        let unique = self.unique.then_some(&row as &dyn Fn(usize) -> u64);
        nbtree::btinsert_batch(scratch.mcx(), index, heap, words.len() / (n + 1), unique, &mut |i, values, isnull| {
            let e = &words[i * (n + 1)..(i + 1) * (n + 1)];
            for (c, &(flip, _)) in columns.iter().enumerate() {
                isnull[c] = c < NULLS && e[n] >> c & 1 != 0;
                values[c] = if isnull[c] { Datum::null() } else { Datum::from_u64(e[c] ^ flip) };
            }
            ItemPointerData::new((e[n] >> 15) as u32, (e[n] >> NULLS) as u16 & 0x7ff)
        })?;
        self.words = words;
        self.words.clear();
        Ok(())
    }

    /// The statement's end: what is still held, the relations opened under the statement's own table lock.
    pub(crate) fn finish(&mut self) -> PgResult<()> {
        if self.words.is_empty() {
            return Ok(());
        }
        let scratch = NodeScratch::new("GravityIndexLater");
        let heap = table::table_open(scratch.mcx(), self.heap, NoLock)?;
        let index = indexam::index_open(scratch.mcx(), self.index, RowExclusiveLock)?;
        let r = self.put(&heap, &index);
        indexam::index_close(index, RowExclusiveLock)?;
        heap.close(NoLock)?;
        r
    }
}

/// A TID's bits of the last word.
fn place(tid: &ItemPointerData) -> u64 {
    (ItemPointerGetBlockNumber(tid) as u64) << 15 | (ItemPointerGetOffsetNumber(tid) as u64) << NULLS
}

fn sort<const W: usize>(words: &mut [u64]) {
    words.as_chunks_mut::<W>().0.sort_unstable();
}

/// The float datum `w` of `bytes` bytes with a zero's sign and a NaN's bits left out; any other type's as it is.
fn usual(bytes: u8, w: u64) -> u64 {
    let of = |zero: bool, nan: bool, d: Datum| if zero { 0 } else if nan { d.as_u64() } else { w };
    match bytes {
        4 => of(f32::from_bits(w as u32) == 0.0, f32::from_bits(w as u32).is_nan(), Datum::from_f32(f32::NAN)),
        8 => of(f64::from_bits(w) == 0.0, f64::from_bits(w).is_nan(), Datum::from_f64(f64::NAN)),
        _ => w,
    }
}

/// `sort` with equal floats of different bits side by side, in their rows' order.
fn sort_by_value<const W: usize>(words: &mut [u64], columns: &[(u64, u64)], floats: &[u8]) {
    let key = |e: &[u64; W]| -> [u64; W] { core::array::from_fn(|c| floats.get(c).map_or(e[c], |&f| usual(f, e[c] ^ columns[c].0) ^ columns[c].0)) };
    words.as_chunks_mut::<W>().0.sort_unstable_by_key(key);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An entry's words order as its index does, NULLs, descending columns and signs with it, and a waiting row's place
    /// lands in its own entry alone, beside its row and its NULL bits.
    #[test]
    fn an_entry_waits_for_its_place() {
        let mut l = Later { heap: 1, index: 2, columns: vec![(SIGN, u64::MAX), (!SIGN, 0)], floats: Vec::new(), odd: false, words: Vec::new(), unique: true, waiting: 0 }; // alloc: Cold
        let (at, null) = (|b, o| ItemPointerData::new(b, o), [false, true]);
        assert!(!l.push(&[Datum::from_i32(-1), Datum::from_i32(5)], &[false; 2], Some(&at(7, 3))));
        assert!(!l.push(&[Datum::from_i32(4), Datum::null()], &null, None));
        assert!(!l.push(&[Datum::from_i32(4), Datum::from_i32(9)], &[false; 2], None));
        assert_eq!((l.len(), l.waiting), (3, 2));
        l.place([at(u32::MAX - 1, 2047), at(8, 1)].into_iter());
        let last: Vec<u64> = l.words.chunks(3).map(|e| e[2]).collect();
        assert_eq!(last, [7 << 15 | 3 << 4, 1 << 47 | (u32::MAX as u64 - 1) << 15 | 2047 << 4 | 2, 2 << 47 | 8 << 15 | 1 << 4]);
        assert!(l.words[0] < l.words[3] && l.words[3] == l.words[6] && l.words[4] < l.words[7]);
        // rows that are not to be had take their entries with them
        l.push(&[Datum::from_i32(1), Datum::from_i32(1)], &[false; 2], None);
        l.place([].into_iter());
        assert_eq!((l.len(), l.waiting), (3, 0));
    }

    /// -0 and 0, and NaNs of any bits, are one key: they lie side by side, the earlier row first.
    #[test]
    fn equal_floats_of_other_bits_sort_together() {
        let mut l = Later { heap: 1, index: 2, columns: vec![(SIGN, u64::MAX)], floats: vec![8], odd: false, words: Vec::new(), unique: true, waiting: 0 }; // alloc: Cold
        let mut rows = |v: &[f64]| {
            v.iter().for_each(|&f| assert!(!l.push(&[Datum::from_f64(f)], &[false], Some(&ItemPointerData::new(1, 1)))));
            let odd = core::mem::take(&mut l.odd);
            if odd { sort_by_value::<2>(&mut l.words, &l.columns, &l.floats) } else { sort::<2>(&mut l.words) }
            let order: Vec<u64> = l.words.chunks(2).map(|e| e[1] >> 47).collect();
            l.words.clear();
            (odd, order)
        };
        assert_eq!(rows(&[2.0, 0.0, 1.0]), (false, vec![1, 2, 0])); // alloc: Cold
        let (odd, order) = rows(&[0.0, f64::NAN, 1.0, -0.0, -f64::NAN, 0.0]);
        assert!(odd && order.windows(3).any(|w| w == [0, 3, 5]) && order.windows(2).any(|w| w == [1, 4]), "{order:?}");
    }
}
