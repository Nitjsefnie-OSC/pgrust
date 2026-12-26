//! W1 of the parallel-writes ladder (scratchpad/night/parallel-writes-design.md
//! §4): receiver-level multi-insert buffering for the table-rewrite
//! DestReceivers (intorel/transientrel receive — CREATE TABLE AS, SELECT
//! INTO, and the matview datafill). Incoming rows are formed in a
//! receiver-owned context and flushed through `heap_insert_many`
//! (one multi-insert WAL record per filled page) instead of one
//! `table_tuple_insert` per row.
//!
//! Donor shape: commands/copy from.rs (CopyMultiInsertBuffer): same
//! flush thresholds, same abort discipline (buffered-but-unflushed
//! copies are simply dropped on the statement's Err path — the receiver's
//! shutdown, which flushes, only runs on success, and the aborted xact kills
//! the flushed ones).
//!
//! This moves the SERIAL rewrite baseline; a leader-drain funnel feeding the
//! same DestReceiver inherits it through the unchanged receive_slot contract.
//!
//! Correctness surface vs the per-tuple path: none new — the session thread
//! still owns every write, same (xid, cid) stamps, same page-fill logic, so
//! heap contents are byte-comparable (page LSNs aside). The WAL record class
//! moves from per-row HEAP INSERT to HEAP2 MULTI_INSERT.
//!
//! FLIPPED ON (regression + regression): `PGRUST_CTAS_MULTIINSERT=0|off` kills,
//! restoring per-tuple inserts. The composition ladder measured the buffer
//! eliminating the write stack's entire serial-loss class (regression letter)
//! on top of regression's own 17-32% serial CTAS wins.

use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

use ::mcx::Mcx;
use ::types_core::xact::CommandId;
use ::types_error::PgResult;
use ::types_rel::Relation;
use ::types_slot::SlotData;

use crate::{BulkInsertStateData, TableAm, WriteMultiInsertBuffer};

// copyfrom.c MAX_BUFFERED_TUPLES / MAX_BUFFERED_BYTES (the byte budget here
// counts materialized tuple images, not input line bytes).
const MAX_BUFFERED_TUPLES: usize = 1000;
const MAX_BUFFERED_BYTES: usize = 65535;

/// `PGRUST_CTAS_MULTIINSERT` (DEFAULT ON since the regression flip; =0|off
/// kills): the W1 write-buffer gate.
/// 0 = unresolved (read env on first use), 1 = OFF, 2 = ON. AtomicU8 +
/// `_set_for_tests` per the contract R-KNOBS idiom so a unit corpus can A/B
/// both paths in one process.
static CTAS_MULTIINSERT: AtomicU8 = AtomicU8::new(0);

pub fn write_multi_insert_enabled() -> bool {
    match CTAS_MULTIINSERT.load(Relaxed) {
        1 => false,
        2 => true,
        _ => {
            let on = !std::env::var("PGRUST_CTAS_MULTIINSERT")
                .is_ok_and(|v| matches!(v.trim(), "0" | "off"));
            CTAS_MULTIINSERT.store(if on { 2 } else { 1 }, Relaxed);
            on
        }
    }
}

/// Same-process A/B lever for the unit corpus.
#[cfg(test)]
pub(crate) fn write_multi_insert_set_for_tests(on: bool) {
    CTAS_MULTIINSERT.store(if on { 2 } else { 1 }, Relaxed);
}

/// Arm the buffer for a rewrite target, or None (per-tuple path) when the
/// switch is off or the AM is not heap (pgrcolumnar keeps its own insert
/// shape; the rewrite receivers only ever target plain/matview heaps).
pub fn write_buffer_begin<'mcx>(rel: &Relation<'mcx>) -> Option<WriteMultiInsertBuffer<'mcx>> {
    if write_multi_insert_enabled() && matches!(TableAm::of(rel), Some(TableAm::Heap)) {
        Some(WriteMultiInsertBuffer::new())
    } else {
        None
    }
}

/// Buffer one incoming row (the receiver's receive_slot body), formed in the buffer's own context: the executor owns and
/// recycles the slot. Oversized rows bypass the buffer: flush the older rows first (heap order stays arrival order), then
/// single-insert so `heap_insert` owns the toast walk for exactly the rows the per-tuple path would toast.
pub fn write_buffer_receive<'mcx>(
    mcx: Mcx<'mcx>,
    rel: &Relation<'mcx>,
    buf: &mut WriteMultiInsertBuffer<'mcx>,
    slot: &mut SlotData<'mcx>,
    cid: CommandId,
    options: i32,
    mut bistate: Option<&mut BulkInsertStateData>,
) -> PgResult<()> {
    let mut formed = exectuples::exec_copy_slot_heap_tuple(slot, mcx, buf.images.mcx())?;
    let row = formed.as_tuple_mut();
    let len = row.t_len as usize;
    if row.has_external() || len > ::heapam::dml::TOAST_TUPLE_THRESHOLD {
        drop(formed);
        write_buffer_flush(rel, buf, cid, options, bistate.as_deref_mut())?;
        return write_single_receive(mcx, rel, &mut buf.own, slot, cid, options, bistate);
    }
    // SAFETY: the image lies in `buf.images`, which only a flush resets, after the view has gone from `buf.tuples`.
    buf.tuples.push(unsafe { ::types_tuple::HeapTupleData::from_raw_parts(row.header_ptr().cast_mut(), row.t_len, row.t_self, row.t_tableOid) });
    core::mem::forget(formed); // its image is the context's
    buf.bytes += len;
    if buf.tuples.len() >= MAX_BUFFERED_TUPLES || buf.bytes >= MAX_BUFFERED_BYTES {
        write_buffer_flush(rel, buf, cid, options, bistate)?;
    }
    Ok(())
}

/// The per-tuple receive body. C's heapam_tuple_insert materializes the
/// incoming slot in the slot's own context (tts_mcxt); the receiver only
/// holds its own `mcx`, so it copies into a slot it owns and inserts that.
pub fn write_single_receive<'mcx>(
    mcx: Mcx<'mcx>,
    rel: &Relation<'mcx>,
    own: &mut Option<SlotData<'mcx>>,
    slot: &mut SlotData<'mcx>,
    cid: CommandId,
    options: i32,
    bistate: Option<&mut BulkInsertStateData>,
) -> PgResult<()> {
    if own.is_none() {
        *own = Some(crate::table_slot_create(mcx, rel)?);
    }
    let own = own.as_mut().expect("just created");
    exectuples::exec_copy_slot(own, slot, mcx, mcx)?;
    crate::table_tuple_insert(mcx, rel, own, cid, options, bistate)?;
    slot.base_mut().tts_tid = own.base().tts_tid;
    Ok(())
}

/// The buffered rows into the heap, a page's at a time. Also the receiver-shutdown tail flush (runs before
/// `table_finish_bulk_insert`, success path only).
pub fn write_buffer_flush<'mcx>(
    rel: &Relation<'mcx>,
    buf: &mut WriteMultiInsertBuffer<'mcx>,
    cid: CommandId,
    options: i32,
    bistate: Option<&mut BulkInsertStateData>,
) -> PgResult<()> {
    if !buf.tuples.is_empty() {
        // C divergence: C inserts these rows one at a time; extend as that path does.
        let r = ::heapam::heap_insert_many(rel, &mut buf.tuples, cid, options | ::tableam_vocab::TABLE_INSERT_SINGLE_PAGE_EXTEND, bistate);
        buf.tuples.clear();
        r?;
    }
    buf.images.reset();
    buf.bytes = 0;
    Ok(())
}
