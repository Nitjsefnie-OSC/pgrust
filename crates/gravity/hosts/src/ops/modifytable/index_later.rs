//! A bulk INSERT's entries of its plain indexes, held back and put in many at a time in each index's order
//! (`nbtree::btinsert_batch`): a leaf is found once for every entry that falls on it, where an entry a row finds its own.
//! Only an index whose entries nothing can miss or fail on before the statement's end: a btree that is not unique, over
//! by-value columns, in a statement whose rows call nothing that could read the table (`WritePlan::defer`, no BEFORE ROW
//! trigger, no CHECK). The entries go in when `ROOM` is full and at the statement's end, before any AFTER trigger
//! (`trigger_stmt::put_later`).
use std::cell::RefCell;
use std::rc::Rc;

use datum::Datum;
use types_error::PgResult;
use types_rel::Relation;
use types_relscan::IndexAmKind;
use types_storage::lock::{NoLock, RowExclusiveLock};
use types_tuple::itemptr::{ItemPointerData, ItemPointerGetBlockNumber, ItemPointerGetOffsetNumber};

use crate::scratch::NodeScratch;

/// Words an index holds back at most: 4 MiB.
const ROOM: usize = 1 << 19;
/// The most columns of an index held back.
const COLUMNS: usize = 4;
const SIGN: u64 = 1 << 63;
const INDOPTION_DESC: i16 = 1;
const INDOPTION_NULLS_FIRST: i16 = 2;

/// One index's entries: a word a column, its unsigned order the index's (any order inserts right, this one fast), then
/// the heap TID above a bit a NULL column.
pub(crate) struct Later {
    heap: types_core::Oid,
    index: types_core::Oid,
    /// What a column's datum is XORed with, and a NULL's word.
    columns: Vec<(u64, u64)>,
    words: Vec<u64>,
}

impl Later {
    /// The holder of `index`'s entries, filed for the statement's end; `None`: this index takes each entry as it comes.
    pub(crate) fn hold(heap: &Relation<'_>, index: &Relation<'_>) -> Option<Rc<RefCell<Later>>> {
        let form = index.rd_index.as_ref()?;
        let n = form.indnatts as usize;
        let plain = IndexAmKind::from_relam(index.rd_rel.relam) == IndexAmKind::Btree && !form.indisunique && !form.indisexclusion && !form.has_indpred && form.indexprs_src.is_none();
        if !plain || n > COLUMNS || n != form.indnkeyatts as usize || !(0..n).all(|c| index.rd_att.compact_attr(c).attbyval) {
            return None;
        }
        let columns = index.rd_indoption.iter().take(n).map(|&o| (if o & INDOPTION_DESC != 0 { !SIGN } else { SIGN }, if o & INDOPTION_NULLS_FIRST != 0 { 0 } else { u64::MAX })).collect(); // alloc: Exec
        let l = Rc::new(RefCell::new(Later { heap: heap.rd_id, index: index.rd_id, columns, words: Vec::new() })); // alloc: Exec
        crate::ops::modifytable::trigger_stmt::later(&l).then_some(l)
    }

    /// One entry; `true`: the holder is full.
    pub(crate) fn push(&mut self, keys: &[Datum], nulls: &[bool], tid: &ItemPointerData) -> bool {
        let mut mask = 0;
        for (c, &(flip, null)) in self.columns.iter().enumerate() {
            mask |= (nulls[c] as u64) << c;
            self.words.push(if nulls[c] { null } else { keys[c].as_u64() ^ flip }); // alloc: Exec
        }
        self.words.push((ItemPointerGetBlockNumber(tid) as u64) << 32 | (ItemPointerGetOffsetNumber(tid) as u64) << 16 | mask); // alloc: Exec
        self.words.len() + self.columns.len() >= ROOM
    }

    /// Every entry held into its index.
    pub(crate) fn put(&mut self, heap: &Relation<'static>, index: &Relation<'static>) -> PgResult<()> {
        let n = self.columns.len();
        match n {
            1 => sort::<2>(&mut self.words),
            2 => sort::<3>(&mut self.words),
            3 => sort::<4>(&mut self.words),
            _ => sort::<5>(&mut self.words),
        }
        let scratch = NodeScratch::new("GravityIndexLater");
        let (words, columns) = (&self.words, &self.columns);
        nbtree::btinsert_batch(scratch.mcx(), index, heap, words.len() / (n + 1), &mut |i, values, isnull| {
            let e = &words[i * (n + 1)..(i + 1) * (n + 1)];
            for (c, &(flip, _)) in columns.iter().enumerate() {
                isnull[c] = e[n] >> c & 1 != 0;
                values[c] = if isnull[c] { Datum::null() } else { Datum::from_u64(e[c] ^ flip) };
            }
            ItemPointerData::new((e[n] >> 32) as u32, (e[n] >> 16) as u16)
        })?;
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

fn sort<const W: usize>(words: &mut [u64]) {
    words.as_chunks_mut::<W>().0.sort_unstable();
}
