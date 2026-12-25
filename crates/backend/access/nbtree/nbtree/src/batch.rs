//! Entries inserted many at a time, in the index's order: each leaf is found once and takes every entry of the batch that
//! falls on it and fits, under one lock. An entry a page cannot take as it stands (full, or inside a posting list) goes
//! the way of a single one (insert.rs), so splits, deduplication and posting splits are those of `_bt_doinsert`.

use ::datum::Datum;
use ::mcx::{Mcx, PgVec};
use ::types_core::{OffsetNumber, INDEX_MAX_KEYS};
use ::types_error::PgResult;
use ::types_nbtree::{P_HIKEY, P_RIGHTMOST, XLOG_BTREE_INSERT_LEAF};
use ::types_rel::Relation;
use ::types_storage::bufpage::PageRef;
use ::types_tuple::itemptr::ItemPointerData;
use ::xloginsert_seams::{XLogRegBuf, REGBUF_STANDARD};
use bufmgr_seams::{self as bufmgr, BufferPin};
use init_small::globals::{EndCriticalSection, StartCriticalSection};

use crate::fcframe::OrderProcFrame;
use crate::insert::{bt_findinsertloc, bt_insertonpg, bt_search_insert, InsertState, StackEntry};
use crate::itup::{index_form_tuple_stack, index_tuple_size, maxalign, set_t_tid, ITup, ITUP_STACK_WORDS};
use crate::page::{bt_relbuf, page_of_mut, page_opaque};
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

/// `n` entries of a non-unique index into it, `entry(i, values, isnull)` giving the `i`th's key cells and heap TID: the
/// column types by value. In the index's order they cost little more than their place on the page; the result is the same
/// in any order.
pub fn btinsert_batch<'mcx>(
    mcx: Mcx<'mcx>,
    rel: &Relation<'mcx>,
    heap_rel: &Relation<'mcx>,
    n: usize,
    entry: &mut dyn FnMut(usize, &mut [Datum], &mut [bool]) -> ItemPointerData,
) -> PgResult<()> {
    debug_assert!(rel.rd_index.as_ref().is_some_and(|i| !i.indisunique));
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
    let mut i = 0;
    while i < n {
        crate::check_for_interrupts()?;
        let itup = form(i)?;
        if i == 0 {
            crate::utils::bt_mkscankey_into(rel, Some(itup), &mut key)?;
        } else {
            // SAFETY: a live image of this index
            unsafe { key.refill(itup, &rel.rd_att) };
        }
        parents.clear();
        let mut st = InsertState::new(itup, &mut key);
        bt_search_insert(rel, heap_rel, &mut st, &mut frame, &mut parents)?;
        predicate_seams::check_for_serializable_conflict_in::call(rel, None, st.buf.as_ref().expect("leaf pinned").block_number())?;
        // SAFETY: st.buf is pinned and write-locked from here to the release
        unsafe {
            let at = bt_findinsertloc(mcx, rel, &mut st, false, false, heap_rel, &mut frame)?;
            let (leaf, itemsz, postingoff) = (st.buf.take().expect("leaf pinned"), st.itemsz, st.postingoff);
            if postingoff != 0 || leaf.page().free_space() < itemsz {
                bt_insertonpg(mcx, rel, heap_rel, Some(&mut key), &mut frame, leaf, None, &mut parents, itup, itemsz, at, postingoff, false)?;
                i += 1;
                continue;
            }
            run.images.clear();
            run.placed.clear();
            run.push(itup, at)?;
            i = gather(rel, &mut key, &mut frame, &leaf, &mut run, i + 1, n, &mut form)?;
            put(rel, &leaf, &run)?;
            bt_relbuf(rel, leaf)?;
        }
    }
    Ok(())
}

/// The entries from `i` on that go to the same leaf, after the run's last and without a posting list to split; the first
/// that does not.
///
/// # Safety
/// `leaf` pinned + write-locked, `run` holding its first entry.
#[allow(clippy::too_many_arguments)]
unsafe fn gather(
    rel: &Relation<'_>,
    key: &mut BtScanInsert,
    frame: &mut OrderProcFrame,
    leaf: &BufferPin,
    run: &mut Run<'_>,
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
        let last = run.placed.len() - 1;
        if bt_compare_itup(rel, key, run.image(last), frame)? <= 0 || (!rightmost && bt_compare(rel, key, &page, P_HIKEY, frame)? > 0) {
            break;
        }
        let Some(at) = place(rel, key, &page, run.placed[last].at, frame)? else { break };
        run.push(itup, at)?;
        room -= size;
        i += 1;
    }
    Ok(i)
}

/// The first offset from `low` on whose tuple is past the key, by steps that double: a run's entries lie close. `None`: the
/// key's TID falls inside a posting list.
fn place(rel: &Relation<'_>, key: &mut BtScanInsert, page: &PageRef<'_>, mut low: OffsetNumber, frame: &mut OrderProcFrame) -> PgResult<Option<OffsetNumber>> {
    let mut high = page.max_offset_number() + 1;
    let (mut step, mut mid) = (1, low);
    while low < high {
        match bt_compare(rel, key, page, mid, frame)? {
            0 => return Ok(None),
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
