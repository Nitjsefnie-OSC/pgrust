//! A bulk INSERT's rows, formed one by one and put into the heap a page's at a time (`heapam::heap_insert_many`: one page
//! lock and one WAL record for all of them), in their order. Only where nothing asks for a row's place before the
//! statement's end: every index holds its entries back too (index_later.rs), RETURNING reads no system column and the
//! AFTER ROW triggers need no more than the row's event. The rows go in when `ROOM` is full, before a row `heap_insert`
//! has to toast, and at the statement's end, ahead of the index entries (`trigger_stmt::put_later`).
//!
//! A row's event is queued as it goes in. Where every AFTER ROW trigger is a foreign key's check of one by-value column, a
//! row whose values earlier rows brought gets none: a check asks for the value alone, and fails for its first row first.
use std::cell::RefCell;
use std::rc::Rc;

use datum::Datum;
use mcx::MemoryContext;
use types_core::xact::CommandId;
use types_error::PgResult;
use types_rel::Relation;
use types_storage::lock::NoLock;
use types_trigger::TriggerDesc;
use types_tuple::{HeapTupleData, ItemPointerData};

use crate::ops::modifytable::index_later::Later;
use crate::ops::modifytable::raw::{cache_mcx, held_tuple};
use crate::ops::modifytable::trigger_stmt::{later, Held};
use crate::scratch::NodeScratch;

/// Rows and image bytes held at most.
const ROOM: (usize, usize) = (1000, 64 << 10);
/// The values remembered of a foreign key's column, each in the one slot its hash names.
const SEEN: usize = 1 << 12;

/// Whether `v` is not the last value its slot saw.
fn fresh(seen: &mut [Option<u64>], v: u64) -> bool {
    let at = v.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - SEEN.trailing_zeros());
    seen[at as usize].replace(v) != Some(v)
}

pub(crate) struct HeldRows {
    heap: types_core::Oid,
    cid: CommandId,
    tuples: Vec<HeapTupleData<'static>>,
    /// Whether the row's event is queued.
    queue: Vec<bool>,
    bytes: usize,
    entries: Vec<Rc<RefCell<Later>>>,
    /// The AFTER ROW triggers' descriptor, and the foreign keys' columns with what they brought (`None`: every row's event).
    triggers: Option<Rc<TriggerDesc<'static>>>,
    checks: Option<Vec<(usize, Box<[Option<u64>]>)>>,
    images: Box<MemoryContext>,
}

impl HeldRows {
    /// The holder of `heap`'s rows, filed for the statement's end with `entries`, every index's holder; `None`: no statement
    /// is running.
    pub(crate) fn file(heap: &Relation<'static>, cid: CommandId, entries: Vec<Rc<RefCell<Later>>>, triggers: Option<Rc<TriggerDesc<'static>>>) -> PgResult<Option<Rc<RefCell<HeldRows>>>> {
        let columns = triggers.as_ref().map_or(Ok(None), |d| trigger::insert_checks_by_value(heap, d))?;
        let checks = columns.map(|c| c.into_iter().map(|a| (a as usize - 1, vec![None; SEEN].into_boxed_slice())).collect()); // alloc: Exec
        let images = Box::new(MemoryContext::new_bump("GravityRowsLater")); // alloc: Exec
        let rows = Rc::new(RefCell::new(HeldRows { heap: heap.rd_id, cid, tuples: Vec::new(), queue: Vec::new(), bytes: 0, entries, triggers, checks, images })); // alloc: Exec
        Ok(later(Held::Rows(Rc::clone(&rows))).then_some(rows))
    }

    /// One row; its place where it could not wait. Its index entries are pushed next, then `settle`.
    pub(crate) fn push(&mut self, heap: &Relation<'static>, values: &[Datum], nulls: &[bool]) -> PgResult<Option<ItemPointerData>> {
        let mut formed = heaptuple::heap_form_row(cache_mcx(&self.images), &heap.rd_att, values, nulls)?;
        let queue = self.triggers.is_some() && self.checks.as_mut().is_none_or(|c| c.iter_mut().fold(false, |any, (a, seen)| !nulls[*a] && fresh(seen, values[*a].as_u64()) || any));
        if heapam::heap_wants_toast(heap, formed.as_tuple()) {
            if !self.tuples.is_empty() {
                drop(formed); // the rows' way into the heap resets the images' context
                self.place(heap)?;
                formed = heaptuple::heap_form_row(cache_mcx(&self.images), &heap.rd_att, values, nulls)?;
            }
            heapam::heap_insert(heap, formed.as_tuple_mut(), self.cid, 0, None)?;
            let tid = formed.as_tuple().t_self;
            drop(formed);
            self.images.reset();
            if queue {
                self.event(heap, tid)?;
            }
            return Ok(Some(tid));
        }
        self.bytes += formed.as_tuple().t_len as usize;
        self.tuples.push(held_tuple(formed.as_tuple_mut())); // alloc: Exec
        core::mem::forget(formed); // its image is the context's, reset once the rows are in
        self.queue.push(queue); // alloc: Exec
        Ok(None)
    }

    /// The rows held into the heap once there are enough of them.
    pub(crate) fn settle(&mut self, heap: &Relation<'static>) -> PgResult<()> {
        if self.tuples.len() < ROOM.0 && self.bytes < ROOM.1 {
            return Ok(());
        }
        self.place(heap)
    }

    /// The statement's end: what is still held, the relation opened under the statement's own lock.
    pub(crate) fn finish(&mut self) -> PgResult<()> {
        if self.tuples.is_empty() {
            return Ok(());
        }
        let scratch = NodeScratch::new("GravityRowsLater");
        let heap = table::table_open(scratch.mcx(), self.heap, NoLock)?;
        let r = self.place(&heap);
        heap.close(NoLock)?;
        r
    }

    fn event(&self, heap: &Relation<'static>, tid: ItemPointerData) -> PgResult<()> {
        trigger::ExecARInsertTriggers(cache_mcx(&self.images), heap, self.triggers.as_ref(), tid, &[], None, None, None)
    }

    fn place(&mut self, heap: &Relation<'static>) -> PgResult<()> {
        let (mut tuples, mut queue) = (core::mem::take(&mut self.tuples), core::mem::take(&mut self.queue));
        self.bytes = 0;
        if tuples.is_empty() {
            return Ok(());
        }
        // a relation extended by many pages hands them out through the free space map, in any order
        let r = heapam::heap_insert_many(heap, &mut tuples, self.cid, tableam_vocab::TABLE_INSERT_SINGLE_PAGE_EXTEND, None);
        for l in &self.entries {
            l.borrow_mut().place(tuples[..if r.is_ok() { tuples.len() } else { 0 }].iter().map(|t| t.t_self));
        }
        r?;
        for (t, _) in tuples.iter().zip(&queue).filter(|(_, &q)| q) {
            self.event(heap, t.t_self)?;
        }
        tuples.clear();
        queue.clear();
        (self.tuples, self.queue) = (tuples, queue);
        self.images.reset();
        self.entries.iter().filter(|l| l.borrow().is_full()).try_for_each(|l| l.borrow_mut().finish())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A value is fresh once while its slot keeps it; a forgotten one is fresh again (one more check, never one less).
    #[test]
    fn a_value_asks_for_its_check_once() {
        let mut seen = vec![None; SEEN]; // alloc: Cold
        assert_eq!((0..100).filter(|&v| fresh(&mut seen, v)).count(), 100);
        assert!(!fresh(&mut seen, 99) && fresh(&mut seen, u64::MAX) && !fresh(&mut seen, u64::MAX));
        let many: Vec<u64> = (0..100_000).collect();
        many.iter().for_each(|&v| assert!(fresh(&mut seen, v) || v < 100));
    }
}
