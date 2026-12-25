//! Entries inserted many at a time, in the index's order: each leaf is found once and takes every entry of the batch that
//! falls on it and fits, under one lock. An entry a page cannot take as it stands (full, or inside a posting list) goes
//! the way of a single one (insert.rs), so splits, deduplication and posting splits are those of `_bt_doinsert`. So does an
//! entry of a unique index that meets a live equal one; past dead ones the leaf's run goes on.

use ::datum::Datum;
use ::mcx::{Mcx, PgVec};
use ::types_core::{OffsetNumber, INDEX_MAX_KEYS};
use ::types_error::{PgError, PgResult, ERRCODE_UNIQUE_VIOLATION};
use ::types_nbtree::{IndexUniqueCheck, P_HIKEY, P_RIGHTMOST, XLOG_BTREE_INSERT_LEAF};
use ::types_rel::Relation;
use ::types_slot::SlotData;
use ::types_snapshot::{SnapshotData, SnapshotType};
use ::types_storage::bufpage::PageRef;
use ::types_tuple::itemptr::ItemPointerData;
use ::xloginsert_seams::{XLogRegBuf, REGBUF_STANDARD};
use bufmgr_seams::{self as bufmgr, BufferPin};
use init_small::globals::{EndCriticalSection, StartCriticalSection};

use crate::fcframe::OrderProcFrame;
use crate::insert::{bt_findinsertloc, bt_insertonpg, bt_search_insert, bt_search_unique, mark_item_dead, set_page_has_garbage, InsertState, StackEntry};
use crate::itup::{bt_tuple_is_posting, index_form_tuple_stack, index_tuple_size, maxalign, set_t_tid, t_tid, ITup, ITUP_STACK_WORDS};
use crate::page::{bt_relbuf, page_item, page_of_mut, page_opaque};
use crate::relation_needs_wal;
use crate::search::{bt_compare, bt_compare_itup, BtScanInsert};

/// From this many entries on, a leaf's run is logged as the page's image: about the size of as many records.
const WHOLE_PAGE: usize = 64;
/// A line pointer's bytes.
const LINE: usize = 4;

/// An entry of a leaf's run: its image in `Run::images` and the offset it goes to before the run's earlier ones moved it.
struct Placed {
    word: usize,
    bytes: usize,
    at: OffsetNumber,
}

struct Run<'mcx> {
    images: PgVec<'mcx, u64>,
    placed: PgVec<'mcx, Placed>,
}

impl Run<'_> {
    /// # Safety: `itup` is a live, 8-aligned image.
    unsafe fn push(&mut self, itup: ITup, at: OffsetNumber) -> PgResult<()> {
        let bytes = index_tuple_size(itup);
        let words = maxalign(bytes) / 8;
        ::mcx::pgvec_reserve(&mut self.placed, 1)?;
        ::mcx::pgvec_reserve(&mut self.images, words)?;
        self.placed.push(Placed { word: self.images.len(), bytes, at });
        self.images.extend_from_slice(core::slice::from_raw_parts(itup.cast::<u64>(), words));
        Ok(())
    }

    fn image(&self, i: usize) -> ITup {
        self.images[self.placed[i].word..].as_ptr().cast()
    }
}

/// The heap rows of equal entries, asked as `_bt_check_unique` asks them, over one fetch: rows of neighbouring keys often
/// share a page.
struct Rows<'mcx> {
    slot: SlotData<'mcx>,
    fetch: ::tableam::IndexFetchTableData<'mcx>,
    dirty: ::tableam::Snapshot<'mcx>,
}

impl<'mcx> Rows<'mcx> {
    fn new(mcx: Mcx<'mcx>, heap_rel: &Relation<'mcx>) -> PgResult<Self> {
        let dirty = SnapshotData::sentinel(mcx, SnapshotType::SNAPSHOT_DIRTY);
        Ok(Rows { slot: ::tableam::table_slot_create(mcx, heap_rel)?, fetch: ::tableam::table_index_fetch_begin(heap_rel)?, dirty: Some(std::rc::Rc::new(dirty)) })
    }

    /// Whether every row equal to the key from `at` on is dead or deleted by this transaction. A live one, or one another
    /// transaction is about to decide on, is `bt_search_unique`'s to wait for or to report, and so is a posting list.
    ///
    /// # Safety
    /// `leaf` pinned + write-locked; `key` without a TID, below the page's high key.
    unsafe fn all_gone(&mut self, mcx: Mcx<'mcx>, rel: &Relation<'mcx>, key: &mut BtScanInsert, leaf: &BufferPin, at: OffsetNumber, frame: &mut OrderProcFrame) -> PgResult<bool> {
        let page = leaf.page();
        for off in at..=page.max_offset_number() {
            let item = page.item_id(off);
            if item.is_dead() {
                continue;
            }
            if bt_compare(rel, key, &page, off, frame)? != 0 {
                break;
            }
            let itup = page_item(&page, item);
            if bt_tuple_is_posting(itup) {
                return Ok(false);
            }
            let (mut tid, mut again, mut all_dead) = (t_tid(itup), false, false);
            if ::tableam::table_index_fetch_tuple(mcx, &mut self.fetch, &mut tid, &mut self.dirty, &mut self.slot, &mut again, Some(&mut all_dead))? {
                ::exectuples::exec_clear_tuple(&mut self.slot, mcx);
                return Ok(false);
            }
            if all_dead {
                mark_item_dead(&page, off);
                set_page_has_garbage(&page);
                bufmgr::mark_buffer_dirty_hint::call(leaf.buffer(), true)?;
            }
        }
        Ok(true)
    }
}

/// `n` entries into an index, `entry(i, values, isnull)` giving the `i`th's key cells and heap TID: the column types by
/// value. In the index's order they cost little more than their place on the page; the result is the same in any order.
///
/// `row` for a unique index, checked at once: the place of the `i`th's row among the statement's rows, entries of one key
/// in that order. The error is the one PostgreSQL's row by row insertion ends with, that of the first row in conflict.
pub fn btinsert_batch<'mcx>(
    mcx: Mcx<'mcx>,
    rel: &Relation<'mcx>,
    heap_rel: &Relation<'mcx>,
    n: usize,
    row: Option<&dyn Fn(usize) -> u64>,
    entry: &mut dyn FnMut(usize, &mut [Datum], &mut [bool]) -> ItemPointerData,
) -> PgResult<()> {
    debug_assert!(rel.rd_index.as_ref().is_some_and(|i| i.indisunique == row.is_some()));
    let natts = rel.rd_att.natts as usize;
    let mut stack = [const { core::mem::MaybeUninit::<u64>::uninit() }; ITUP_STACK_WORDS];
    let mut form = |i: usize| -> PgResult<ITup> {
        let (mut values, mut isnull) = ([Datum::null(); INDEX_MAX_KEYS as usize], [false; INDEX_MAX_KEYS as usize]);
        let tid = entry(i, &mut values[..natts], &mut isnull[..natts]);
        let itup = index_form_tuple_stack(&rel.rd_att, &values[..natts], &isnull[..natts], &mut stack)?.expect("a by-value entry's image");
        // SAFETY: the image just formed in `stack`
        unsafe { set_t_tid(itup.cast_mut(), tid) };
        Ok(itup)
    };
    let mut frame = OrderProcFrame::new();
    let mut key = BtScanInsert::new();
    let mut run = Run { images: PgVec::new_in(mcx), placed: PgVec::new_in(mcx) };
    let mut parents: PgVec<'mcx, StackEntry> = PgVec::new_in(mcx);
    let mut rows = row.map(|_| Rows::new(mcx, heap_rel)).transpose()?;
    // the first row in conflict so far, and its error
    let mut conflict: Option<(u64, Box<PgError>)> = None;
    let mut i = 0;
    while i < n {
        crate::check_for_interrupts()?;
        if let (Some(row), Some((first, _))) = (row, &conflict) {
            if row(i) > *first {
                i += 1;
                continue;
            }
        }
        let itup = form(i)?;
        if i == 0 {
            crate::utils::bt_mkscankey_into(rel, Some(itup), &mut key)?;
        } else {
            // SAFETY: a live image of this index
            unsafe { key.refill(itup, &rel.rd_att) };
        }
        parents.clear();
        // a NULL conflicts with nothing
        let check = row.filter(|_| !key.anynullkeys);
        let mut st = InsertState::new(itup, &mut key);
        if let Some(row) = check {
            st.itup_key.scantid = None;
            // no heap page is kept pinned over a wait for another transaction
            if let Some(r) = rows.as_mut() {
                ::tableam::table_index_fetch_reset(&mut r.fetch);
            }
            match bt_search_unique(mcx, rel, heap_rel, &mut st, IndexUniqueCheck::UNIQUE_CHECK_YES, &mut frame, &mut parents) {
                Err(e) if e.sqlstate() == ERRCODE_UNIQUE_VIOLATION => {
                    conflict = Some((row(i), e));
                    i += 1;
                    continue;
                }
                r => r?,
            };
        } else {
            bt_search_insert(rel, heap_rel, &mut st, &mut frame, &mut parents)?;
        }
        predicate_seams::check_for_serializable_conflict_in::call(rel, None, st.buf.as_ref().expect("leaf pinned").block_number())?;
        // SAFETY: st.buf is pinned and write-locked from here to the release
        unsafe {
            let at = bt_findinsertloc(mcx, rel, &mut st, check.is_some(), false, heap_rel, &mut frame)?;
            let (leaf, itemsz, postingoff) = (st.buf.take().expect("leaf pinned"), st.itemsz, st.postingoff);
            if postingoff != 0 || leaf.page().free_space() < itemsz {
                bt_insertonpg(mcx, rel, heap_rel, Some(&mut key), &mut frame, leaf, None, &mut parents, itup, itemsz, at, postingoff, false)?;
                i += 1;
                continue;
            }
            run.images.clear();
            run.placed.clear();
            run.push(itup, at)?;
            i = gather(mcx, rel, &mut key, &mut frame, &leaf, &mut run, rows.as_mut(), i + 1, n, &mut form)?;
            put(rel, &leaf, &run)?;
            bt_relbuf(rel, leaf)?;
        }
    }
    if let Some(r) = rows {
        ::tableam::table_index_fetch_end(r.fetch);
    }
    conflict.map_or(Ok(()), |(_, e)| Err(e))
}

/// The entries from `i` on that go to the same leaf, after the run's last and without a posting list to split; the first
/// that does not. `rows`: the index is unique, and an entry whose key a live row holds is none of them.
///
/// # Safety
/// `leaf` pinned + write-locked, `run` holding its first entry.
#[allow(clippy::too_many_arguments)]
unsafe fn gather<'mcx>(
    mcx: Mcx<'mcx>,
    rel: &Relation<'mcx>,
    key: &mut BtScanInsert,
    frame: &mut OrderProcFrame,
    leaf: &BufferPin,
    run: &mut Run<'_>,
    mut rows: Option<&mut Rows<'mcx>>,
    mut i: usize,
    n: usize,
    form: &mut dyn FnMut(usize) -> PgResult<ITup>,
) -> PgResult<usize> {
    let page = leaf.page();
    let rightmost = P_RIGHTMOST(&page_opaque(&page));
    let mut room = page.free_space() - maxalign(run.placed[0].bytes);
    while i < n {
        let itup = form(i)?;
        let size = maxalign(index_tuple_size(itup)) + LINE;
        if size > room {
            break;
        }
        key.refill(itup, &rel.rd_att);
        // by its key alone an entry equal to the run's last or to the high key compares 0
        let tid = key.scantid.take_if(|_| rows.is_some() && !key.anynullkeys);
        let last = run.placed.len() - 1;
        if bt_compare_itup(rel, key, run.image(last), frame)? <= 0 || (!rightmost && bt_compare(rel, key, &page, P_HIKEY, frame)? >= tid.is_none() as i32) {
            break;
        }
        let mut low = run.placed[last].at;
        if let (Some(rows), Some(_)) = (rows.as_deref_mut(), tid) {
            low = place(rel, key, &page, low, true, frame)?.expect("a lower bound");
            if !rows.all_gone(mcx, rel, key, leaf, low, frame)? {
                break;
            }
            key.scantid = tid;
        }
        let Some(at) = place(rel, key, &page, low, false, frame)? else { break };
        run.push(itup, at)?;
        room -= size;
        i += 1;
    }
    Ok(i)
}

/// The first offset from `low` on whose tuple is past the key, by steps that double: a run's entries lie close. `equal`: past
/// it or equal, for a key without its TID. `None`: the key's TID falls inside a posting list.
fn place(rel: &Relation<'_>, key: &mut BtScanInsert, page: &PageRef<'_>, mut low: OffsetNumber, equal: bool, frame: &mut OrderProcFrame) -> PgResult<Option<OffsetNumber>> {
    let mut high = page.max_offset_number() + 1;
    let (mut step, mut mid) = (1, low);
    while low < high {
        match bt_compare(rel, key, page, mid, frame)? {
            0 if !equal => return Ok(None),
            1.. => {
                low = mid + 1;
                mid = (low + step).min(low + (high - low) / 2);
                step *= 2;
            }
            _ => {
                high = mid;
                mid = low + (high - low) / 2;
            }
        }
    }
    Ok(Some(low))
}

/// The run onto its page, and into the WAL.
///
/// # Safety
/// `leaf` pinned + write-locked; every entry of `run` fits it.
unsafe fn put(rel: &Relation<'_>, leaf: &BufferPin, run: &Run<'_>) -> PgResult<()> {
    let wal = relation_needs_wal(rel);
    let whole = run.placed.len() >= WHOLE_PAGE;
    // an ERROR from here to the end is a PANIC, as in `bt_insertonpg`
    StartCriticalSection();
    bufmgr::mark_buffer_dirty::call(leaf.buffer())?;
    for (j, p) in run.placed.iter().enumerate() {
        let (image, at) = (core::slice::from_raw_parts(run.image(j), p.bytes), p.at + j as OffsetNumber);
        if page_of_mut(leaf).add_item(image, at, 0).is_none() {
            panic!("failed to add new item to block {} in index \"{}\"", leaf.block_number(), rel.name());
        }
        if wal && !whole {
            let reg = XLogRegBuf { block_id: 0, buffer: leaf.buffer(), flags: REGBUF_STANDARD, bufdata: &[image] };
            let lsn = ::xloginsert_seams::xlog_insert_record::call(::rmgr::RM_BTREE_ID as u8, XLOG_BTREE_INSERT_LEAF, 0, &[&crate::wal::xl_btree_insert(at)], &[reg])?;
            page_of_mut(leaf).set_lsn(lsn);
        }
    }
    if wal && whole {
        ::xloginsert_seams::log_newpage_buffer::call(leaf.buffer(), true)?;
    }
    EndCriticalSection();
    Ok(())
}
