//! Rows alone in their partition (`KFLAG_APART`): a sort that only brings a window's partitions together, whose reader sees
//! no order among them, orders nothing for a row that has its partition to itself. A run is then put as its rows came, beside
//! a sketch of every row's partition keys; the reader hands the rows out run after run, sets aside those whose partition the
//! sketch has seen twice, and hands those out ordered at the end. The sketch errs one way only: a row alone may be set aside,
//! never the reverse.
//!
//! The stream's first run decides: where more than a quarter of its rows repeat a partition, every run is ordered and merged
//! as any sort's. Serial producers of var rows only (lowerv4 ops/sort/exact_feed.rs `lone_reader` flags the keys).
use core::cmp::Ordering;

use gravity_abi::breaker::SortRun;
use gravity_abi::program::{partial, MERGE_FRESH, SPILL_MERGE_BEGIN, SPILL_MERGE_BIG, SPILL_MERGE_WRITE, SPILL_RUNS, SPILL_RUN_BASE, SPILL_RUN_OPEN};
use gravity_abi::status::{unsupported, CANCELLED, ERROR, UNSUPPORTED_SCRATCH};
use gravity_abi::Ctx;

use super::rowsort::{tbl_shape, var_shape, RowCmp};
use super::runmerge::{at, fill, head_ready, lay, merge_passes, rec_len, spill};
use crate::ops::sort::polled::{sort_by, Poll};
use crate::ops::sort::rowsort::{KFLAG_APART, KFLAG_USER};
use crate::ops::sort::runmerge::{fixed_bytes, min_buf, Cmp, RunCur, RunMerge, HELD, RUNMERGE_KIND};

/// The sketch's header; its words follow. A word holds 32 cells of two bits: a partition's two cells count none, one, many.
#[repr(C)]
struct Sketch {
    /// Runs are put as they came (else the first run said to order them).
    on: u64,
    /// The words, a power of two.
    words: u64,
}

/// The sketch's words: a quarter of the sort's region, between 256 KiB and 64 MiB.
fn sketch_words(region: usize) -> usize {
    (region / 4).clamp(1 << 18, 1 << 26).next_power_of_two() / 8
}

/// The sketch's key among the host's big buffers (`SPILL_MERGE_BIG`): beside the merge's (`own`), D1330's big run's
/// (`own + 1`) and a merge join's window's (`own + 2`).
fn sketch_key(own: *mut u8) -> u64 {
    own as u64 + 3
}

unsafe fn sketch_of(ctx: *mut Ctx, own: *mut u8) -> Result<*mut Sketch, i64> {
    match spill(ctx, SPILL_MERGE_BIG, [sketch_key(own), u64::MAX].as_ptr() as i64) {
        p if p < 0 => Err(p),
        p => Ok(p as usize as *mut Sketch),
    }
}

/// The leading keys of `tbl` whose equal values are a partition's and whose order no one sees: none for a fixed row, or where
/// a key's comparator is the user's, called on the pairs PostgreSQL calls it on.
unsafe fn keys(tbl: *const u32) -> usize {
    let Some(v) = var_shape(tbl) else { return 0 };
    let (n, flags) = (tbl_shape(tbl).1 / 2, |k: usize| *v.keys.add(2 * k + 1));
    let lead = (0..n).take_while(|&k| flags(k) & KFLAG_APART != 0).count();
    if lead != 0 && (0..n).any(|k| flags(k) & KFLAG_USER != 0) { 0 } else { lead }
}

/// A row's place in the sketch: its word and the low bits of its two cells. Equal keys have equal `[flags, word]` pairs.
#[inline(always)]
unsafe fn cells(words: u64, row: *const u8, keys: usize) -> (usize, u64) {
    let mut h = 0u64;
    for k in 0..keys {
        let [flags, word] = (row as *const [u64; 2]).add(k).read_unaligned();
        let x = (h ^ word ^ flags.rotate_left(56)) as u128 * 0x9e37_79b9_7f4a_7c15;
        h = x as u64 ^ (x >> 64) as u64;
    }
    ((h >> 10 & (words - 1)) as usize, 1 << (h & 31) * 2 | 1 << (h >> 5 & 31) * 2)
}

/// `run` (not empty) is put as its rows lie, its partitions noted; false: it is ordered as any sort's run.
/// # Safety
/// `run` is a live var run of `tbl`'s rows, the pipeline's own or its big run.
pub(super) unsafe fn note(ctx: *mut Ctx, run: *const SortRun, tbl: *const u32) -> Result<bool, i64> {
    let nkey = keys(tbl);
    if nkey == 0 || (*ctx).width != 1 {
        return Ok(false);
    }
    let own = partial(ctx);
    let first = match spill(ctx, SPILL_RUNS, 0) {
        n if n < 0 => return Err(n),
        n => n == 0,
    };
    let mut s = sketch_of(ctx, own)?;
    if first {
        let region = SortRun::region_bytes(own, *tbl);
        if region < fixed_len() + 3 * buf_len(region, *tbl as usize) {
            if !s.is_null() {
                (*s).on = 0;
            }
            return Ok(false);
        }
        let words = sketch_words(region);
        let bytes = size_of::<Sketch>() + 8 * words;
        if s.is_null() {
            s = spill(ctx, SPILL_MERGE_BIG, [sketch_key(own), bytes as u64].as_ptr() as i64) as usize as *mut Sketch;
            if s.is_null() {
                return Err(ERROR);
            }
        }
        core::ptr::write_bytes(s as *mut u8, 0, bytes);
        *s = Sketch { on: 1, words: words as u64 };
    } else if s.is_null() || (*s).on == 0 {
        return Ok(false);
    }
    let (at, words) = (s.add(1) as *mut u64, (*s).words);
    let (n, rb, rows) = ((*run).len as usize, (*run).row_bytes as usize, (*run).row(0));
    let mut again = 0;
    for i in 0..n {
        let (w, m) = cells(words, rows.add(i * rb), nkey);
        let w = at.add(w);
        again += (*w & m == m) as usize;
        *w |= m | (*w & m) << 1;
    }
    if first && 4 * again > n {
        (*s).on = 0;
    }
    Ok((*s).on != 0)
}

/// The reading's state, behind the one cursor's merge header (`fixed_bytes(1)`). The region past it: the cursor's buffer, a
/// buffer a set-aside run is written through, and the rows set aside (their bytes from below, their places from above).
#[repr(C)]
struct Apart {
    sketch: *const Sketch,
    keys: u64,
    stream: u64,
    /// The put runs, and the next one to open.
    runs: u32,
    next: u32,
    /// The set-aside runs written, the first one's token.
    first: u32,
    written: u32,
    /// The rows set aside, from the region's base; their bytes so far and their count.
    area: u64,
    room: u64,
    used: u64,
    rows: u64,
    /// The runs are read: the rows set aside are handed out, this one next.
    listed: u64,
    at: u64,
    seen: u64,
}

/// `RunMerge::_pad`'s last byte: the merge is this reading.
const APART: usize = 6;

pub(super) fn reads(m: &RunMerge) -> bool {
    m._pad[APART] != 0
}

/// The most bytes read or written at once: a fill's 64 KiB twice, so a record cut at its end moves seldom.
const BUF: usize = 1 << 17;

/// The bytes of one of the two buffers in a region of `usable`.
fn buf_len(usable: usize, rec: usize) -> usize {
    (usable / 8).clamp(min_buf(rec, true), BUF.max(rec)) & !7
}

/// The bytes before the buffers.
fn fixed_len() -> usize {
    fixed_bytes(1) + size_of::<Apart>()
}

/// The emit's open over a stream whose runs were put as they came: `None` where they are ordered (or there are none), and the
/// merge is laid as any other.
/// # Safety
/// As `runmerge::open_var_in`'s.
pub(super) unsafe fn open(ctx: *mut Ctx, own: *mut u8, usable: usize, tbl: *const u32, rec_off: u16, stream: u64) -> Result<Option<()>, i64> {
    let nkey = keys(tbl);
    if nkey == 0 {
        return Ok(None);
    }
    let sketch = sketch_of(ctx, own)?;
    let runs = match spill(ctx, SPILL_RUNS, stream as i64) {
        n if n < 0 => return Err(ERROR),
        n => n as u32,
    };
    if sketch.is_null() || (*sketch).on == 0 || runs == 0 {
        return Ok(None);
    }
    // the buffers of a reading laid before, as `lay` frees a merge's
    if spill(ctx, SPILL_MERGE_BIG, [own as u64, 0].as_ptr() as i64) < 0 {
        return Err(ERROR);
    }
    let rec = *tbl as usize;
    let (fixed, buf) = (fixed_len(), buf_len(usable, rec));
    if usable < fixed + 3 * buf {
        return Err(unsupported(UNSUPPORTED_SCRATCH));
    }
    core::ptr::write_bytes(own, 0, fixed);
    let vo = rec_off.to_le_bytes();
    *(own as *mut RunMerge) = RunMerge { nruns: 1, rec: rec as u32, buf: buf as u32, heap_len: 1, emitted: 0, _pad: [0, 1, 1, vo[0], vo[1], 0, 1], kind: RUNMERGE_KIND, region: 0, active: 0, tag: 0, based: 0, state: 0, total: 0, last: 0, reader: 0 };
    let area = fixed + 2 * buf;
    let a = &mut *(own.add(fixed_bytes(1)) as *mut Apart);
    *a = Apart { sketch, keys: nkey as u64, stream, runs, next: 0, first: 0, written: 0, area: area as u64, room: ((usable - area) & !7) as u64, used: 0, rows: 0, listed: 0, at: 0, seen: 0 };
    let c = &mut *(own.add(size_of::<RunMerge>()) as *mut RunCur);
    (c.cap, c.off) = (buf as u32, fixed as i64);
    next_run(ctx, a, c)?;
    Ok(Some(()))
}

/// The cursor on the next put run, its buffer kept; false past the last.
unsafe fn next_run(ctx: *mut Ctx, a: &mut Apart, c: &mut RunCur) -> Result<bool, i64> {
    if a.next == a.runs {
        return Ok(false);
    }
    match spill(ctx, SPILL_RUN_OPEN, (a.next as u64 | a.stream << 32) as i64) {
        h if h < 0 => return Err(ERROR),
        h => (c.handle, c.pos, c.len) = (h as u32, 0, 0),
    }
    a.next += 1;
    Ok(true)
}

/// The cursor's next record whole in its buffer, from the runs behind where its own is over; false past the last run.
#[inline]
unsafe fn ready(ctx: *mut Ctx, own: *mut u8, m: &mut RunMerge, a: &mut Apart, c: &mut RunCur) -> Result<bool, i64> {
    if head_ready(m, own, c) {
        return Ok(true);
    }
    while m.heap_len != 0 {
        if fill(ctx, own, m, c)? {
            return Ok(true);
        }
        m.heap_len = next_run(ctx, a, c)? as u32;
    }
    Ok(false)
}

/// The next row where it lies in the region, null past the last (`runmerge::next`'s contract; `rc` may lie in the region).
/// # Safety
/// `own` holds a reading `open` laid.
pub(super) unsafe fn next(ctx: *mut Ctx, own: *mut u8, rc: &RowCmp) -> Result<*mut u8, i64> {
    let m = &mut *(own as *mut RunMerge);
    let a = &mut *(own.add(fixed_bytes(1)) as *mut Apart);
    let c = &mut *(own.add(size_of::<RunMerge>()) as *mut RunCur);
    if a.listed != 0 {
        return Ok(listed(own, m, a));
    }
    if m.state & HELD != 0 {
        m.state &= !HELD;
        c.pos += rec_len(m, at(own, c, c.pos)) as u32;
    }
    let (sketch, words) = (a.sketch.add(1) as *const u64, (*a.sketch).words);
    while ready(ctx, own, m, a, c)? {
        a.seen += 1;
        // D2217, as a merge's rows
        if a.seen & 1023 == 0 && crate::util::interrupted(ctx) {
            return Err(CANCELLED);
        }
        let row = at(own, c, c.pos);
        let len = rec_len(m, row);
        if len < m.rec as usize {
            return Err(unsupported(UNSUPPORTED_SCRATCH)); // D2217: a corrupt run that never advances
        }
        let (w, cells) = cells(words, row, a.keys as usize);
        if *sketch.add(w) >> 1 & cells == cells {
            set_aside(ctx, own, m, a, row, len, rc)?;
            c.pos += len as u32;
            continue;
        }
        m.last = row as i64 - own as i64;
        m.emitted += 1;
        if m.emitted == m.total {
            // the last of the rows: the runs read to their end, which closes them and moves nothing
            c.pos += len as u32;
            m.active = ready(ctx, own, m, a, c)? as u8;
        } else {
            m.state |= HELD;
        }
        return Ok(row);
    }
    if a.written == 0 {
        order(ctx, own, a, rc)?;
        a.listed = 1;
        return Ok(listed(own, m, a));
    }
    // more was set aside than the region holds: its runs merged as any sort's
    let rc = *rc; // `lay` writes over the one in the region
    write_run(ctx, own, m, a, &rc)?;
    let cmp = Cmp { by: &|a, b| rc.cmp(a, b), head: Some(&|a| rc.lead(a)) };
    let (stream, region, rec, var) = (a.stream, m.region as usize, m.rec as usize, Some(u16::from_le_bytes([m._pad[3], m._pad[4]])));
    let was = RunMerge { ..core::ptr::read(m) };
    if stream != 0 && spill(ctx, SPILL_RUN_BASE, own as i64) < 0 {
        return Err(ERROR);
    }
    let ranges = merge_passes(ctx, own, region, rec, stream, var, cmp, (a.first, a.written as usize, 1))?;
    let token = |r: usize| if r < ranges[0].1 { ranges[0].0 + r as u32 } else { ranges[1].0 + (r - ranges[0].1) as u32 };
    lay(ctx, own, region, rec, 0, true, var, cmp, ranges[0].1 + ranges[1].1, &|r| spill(ctx, SPILL_RUN_OPEN, (token(r) as u64 | stream << 32) as i64))?;
    let m = &mut *(own as *mut RunMerge);
    (m.region, m.active, m.tag, m.reader, m.emitted, m.total, m.based) = (was.region, was.active, was.tag, was.reader, was.emitted, was.total, was.based);
    super::runmerge::next(ctx, own, cmp)
}

/// The next of the ordered rows set aside.
unsafe fn listed(own: *mut u8, m: &mut RunMerge, a: &mut Apart) -> *mut u8 {
    if a.at == a.rows {
        m.active = 0;
        return core::ptr::null_mut();
    }
    let row = own.add(8 * *places(own, a).add(a.at as usize) as usize);
    a.at += 1;
    m.last = row as i64 - own as i64;
    m.emitted += 1;
    m.active = (m.emitted != m.total) as u8;
    row
}

/// The places (in words from the region's base) of the rows set aside, the newest first; as many before them are free to
/// order them through.
unsafe fn places(own: *mut u8, a: &Apart) -> *mut u32 {
    own.add((a.area + a.room) as usize - 4 * a.rows as usize) as *mut u32
}

/// A row set aside; past the area's room the rows there are written as an ordered run first.
#[inline(never)]
unsafe fn set_aside(ctx: *mut Ctx, own: *mut u8, m: &RunMerge, a: &mut Apart, row: *const u8, len: usize, rc: &RowCmp) -> Result<(), i64> {
    if a.used + len as u64 + 8 * (a.rows + 1) > a.room {
        write_run(ctx, own, m, a, rc)?;
        if len as u64 + 8 > a.room {
            let token = begin_run(ctx, a)?;
            return write(ctx, a, token, row, len);
        }
    }
    let to = own.add((a.area + a.used) as usize);
    core::ptr::copy_nonoverlapping(row, to, len);
    a.used += len as u64;
    a.rows += 1;
    *places(own, a) = ((to as usize - own as usize) / 8) as u32;
    Ok(())
}

/// The rows set aside ordered by their places.
unsafe fn order(ctx: *mut Ctx, own: *mut u8, a: &Apart, rc: &RowCmp) -> Result<(), i64> {
    if a.rows == 0 {
        return Ok(());
    }
    let (n, at) = (a.rows as usize, places(own, a));
    let (v, scratch) = (core::slice::from_raw_parts_mut(at, n), core::slice::from_raw_parts_mut(at.sub(n), n));
    let row = |x: u32| own.add(8 * x as usize) as *const u8;
    let pending = || crate::util::interrupted(ctx);
    sort_by(&mut Poll::new(&pending), v, scratch, |&x, &y| -> Ordering { rc.cmp(row(x), row(y)) }).map_err(|_| CANCELLED)
}

unsafe fn begin_run(ctx: *mut Ctx, a: &mut Apart) -> Result<u32, i64> {
    let fresh = if a.written == 0 { MERGE_FRESH } else { 0 };
    let token = match spill(ctx, SPILL_MERGE_BEGIN, (a.stream | fresh) as i64) {
        t if t < 0 => return Err(ERROR),
        t => t as u32,
    };
    if a.written == 0 {
        a.first = token;
    }
    a.written += 1;
    Ok(token)
}

unsafe fn write(ctx: *mut Ctx, a: &Apart, token: u32, p: *const u8, len: usize) -> Result<(), i64> {
    let w = [a.stream, token as u64, p as u64, len as u64];
    if len != 0 && spill(ctx, SPILL_MERGE_WRITE, w.as_ptr() as i64) < 0 {
        return Err(ERROR);
    }
    Ok(())
}

/// The rows set aside written as one ordered run of the stream's merged runs (pass 0's), the area empty again.
unsafe fn write_run(ctx: *mut Ctx, own: *mut u8, m: &RunMerge, a: &mut Apart, rc: &RowCmp) -> Result<(), i64> {
    if a.rows == 0 {
        return Ok(());
    }
    order(ctx, own, a, rc)?;
    let token = begin_run(ctx, a)?;
    let (cap, mut held) = (m.buf as usize, 0);
    let out = own.add(a.area as usize - cap);
    let at = places(own, a);
    for i in 0..a.rows as usize {
        if i & 1023 == 1023 && crate::util::interrupted(ctx) {
            return Err(CANCELLED);
        }
        let row = own.add(8 * *at.add(i) as usize);
        let len = rec_len(m, row);
        if held + len > cap {
            write(ctx, a, token, out, held)?;
            held = 0;
        }
        if len > cap {
            write(ctx, a, token, row, len)?;
        } else {
            core::ptr::copy_nonoverlapping(row, out.add(held), len);
            held += len;
        }
    }
    write(ctx, a, token, out, held)?;
    (a.used, a.rows) = (0, 0);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_abi::{sort_begin, sort_next, sort_stop, sort_total, SortSpec, SORT_MODE_MERGE, VAR_TBL, VAR_WIDTH};
    use crate::ops::sort::entries::{sort_full_res_var, sort_last_res_var};
    use core::cell::RefCell;
    use gravity_abi::program::{ProgramBlock, MERGED_RUN, SPILL_RUN_FILL, SPILL_RUN_PUT, SPILL_RUN_ROWS};

    /// The driver's run ops over memory: the put runs, a pass's merged runs, the open readers, the big buffers by key.
    #[derive(Default)]
    struct Fake {
        puts: Vec<Vec<u8>>,
        rows: u64,
        passes: Vec<Vec<Vec<u8>>>,
        readers: Vec<Option<(Vec<u8>, usize)>>,
        bigs: Vec<(u64, Vec<u64>)>,
        /// Where the fills go, the region where 0.
        base: usize,
    }

    thread_local!(static FAKE: RefCell<Fake> = RefCell::new(Fake::default()));

    unsafe extern "C" fn fake_spill(ctx: *mut Ctx, op: u32, arg: u64) -> i64 {
        use gravity_abi::program::{SPILL_WORK_GIVE, SPILL_WORK_TAKE, SPILL_WORK_TRY, SPILL_WORK_WITHIN};
        let own = partial(ctx);
        let w = arg as usize as *const u64;
        FAKE.with_borrow_mut(|f| match op {
            SPILL_RUNS => f.puts.len() as i64,
            SPILL_RUN_ROWS => f.rows as i64,
            SPILL_RUN_PUT => {
                let run = &mut *(own as *mut SortRun);
                f.puts.push(core::slice::from_raw_parts(run.row(0), run.dense_bytes()).to_vec()); // alloc: Cold
                f.rows += run.len as u64;
                0
            }
            SPILL_MERGE_BEGIN => {
                let pass = (arg >> 32 & 0x3fff_ffff) as usize;
                if arg & MERGE_FRESH != 0 {
                    f.passes.truncate(pass);
                    f.passes.push(Vec::new()); // alloc: Cold
                }
                f.passes[pass].push(Vec::new()); // alloc: Cold
                (MERGED_RUN | (pass as u32) << 20 | (f.passes[pass].len() - 1) as u32) as i64
            }
            SPILL_MERGE_WRITE => {
                let token = *w.add(1) as u32 & !MERGED_RUN;
                f.passes[token as usize >> 20][token as usize & 0xfffff].extend_from_slice(core::slice::from_raw_parts(*w.add(2) as *const u8, *w.add(3) as usize));
                0
            }
            SPILL_RUN_OPEN => {
                let token = arg as u32;
                let bytes = if token & MERGED_RUN != 0 { f.passes[(token & !MERGED_RUN) as usize >> 20][token as usize & 0xfffff].clone() } else { f.puts[token as usize].clone() }; // alloc: Cold
                f.readers.push(Some((bytes, 0))); // alloc: Cold
                f.readers.len() as i64 - 1
            }
            SPILL_RUN_FILL => {
                let (h, off, cap) = ((arg & 0xffff) as usize, (arg >> 16 & 0xffff_ffff) as usize, (arg >> 48) as usize);
                let Some((b, pos)) = f.readers[h].as_mut() else { return 0 };
                let n = (b.len() - *pos).min(cap).min(5000); // short reads, as a file's
                let to = if f.base == 0 { own } else { f.base as *mut u8 };
                core::ptr::copy_nonoverlapping(b.as_ptr().add(*pos), to.add(off), n);
                *pos += n;
                if n == 0 {
                    f.readers[h] = None;
                }
                n as i64
            }
            SPILL_MERGE_BIG => {
                let (key, bytes) = (*w, *w.add(1));
                match bytes {
                    0 => f.bigs.retain(|b| b.0 != key),
                    u64::MAX => return f.bigs.iter().find(|b| b.0 == key).map_or(0, |b| b.1.as_ptr() as i64),
                    _ => {
                        f.bigs.push((key, vec![!0; bytes.div_ceil(8) as usize])); // alloc: Cold
                        return f.bigs[f.bigs.len() - 1].1.as_ptr() as i64;
                    }
                }
                0
            }
            SPILL_RUN_BASE => {
                f.base = arg as usize;
                0
            }
            SPILL_WORK_TAKE | SPILL_WORK_WITHIN | SPILL_WORK_TRY => 1,
            SPILL_WORK_GIVE => 0,
            _ => ERROR,
        })
    }

    const RB: usize = 72;

    /// `[flags, word]` of the text and of the number, their datums, the null bytes, the record word, the text's slot.
    fn table(more: u32) -> [u32; 14] {
        let spec = SortSpec::pack(&[(Some((64, VAR_WIDTH)), false), (None, false)]).unwrap().0;
        [RB as u32, 4, 2 | VAR_TBL, 0, spec as u32, (spec >> 32) as u32, 1, 56, 0, 64, 0, KFLAG_APART | crate::ops::sort::rowsort::KFLAG_HASHED | more, 0, 0]
    }

    /// The rows `(text, number)` sorted through a region of `bytes`; `None` for a NULL text. The rows as they come out, how
    /// many runs were put, whether they were put as they came, and the runs set aside.
    fn sorted(rows: &[(Option<Vec<u8>>, u64)], bytes: usize, tbl: &[u32; 14]) -> (Vec<(Option<Vec<u8>>, u64)>, usize, bool, usize) {
        FAKE.set(Fake::default());
        let mut program = Box::new(ProgramBlock::NONE); // alloc: Cold
        program.spill = Some(fake_spill);
        let mut own = vec![0u64; bytes / 8]; // alloc: Cold
        let own = own.as_mut_ptr() as *mut u8;
        let mut partials = Box::new(gravity_abi::Partials::two(own, [core::ptr::null_mut(); 2])); // alloc: Cold
        // SAFETY: a ctx is plain words, zero their closed state; the region is `bytes` zeroed bytes armed as a run's share.
        unsafe {
            let mut ctx: Ctx = core::mem::zeroed();
            program.partial = &mut *partials;
            let mut out: Box<gravity_abi::Out> = Box::new(core::mem::zeroed()); // alloc: Cold
            (ctx.width, ctx.program, ctx.out) = (1, &mut *program, &mut *out);
            let ctx: *mut Ctx = &mut ctx;
            (own as *mut u32).add(2).write(bytes as u32);
            let run: *mut SortRun = SortRun::at_share(own, RB as u32);
            for (text, number) in rows {
                let size = text.as_ref().map_or(0, |t| t.len() as u32 + 4);
                let room = if size == 0 { 0 } else { crate::host_abi::var_alloc(size) };
                let mut top = if (*run).len < (*run).cap { (*run).reserve_var(room) } else { None };
                if top.is_none() {
                    assert_eq!(sort_full_res_var(ctx, run as *mut u8, tbl.as_ptr()), 0);
                    top = (*run).reserve_var(room);
                }
                let (p, copy) = ((*run).push(), own.add(top.expect("room for a row") as usize));
                // three words for all texts: many differ under one word
                let word = text.as_ref().map_or(0, |t| t.iter().fold(7u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3)) >> 8);
                *(p as *mut [u64; 9]) = [if size == 0 { 2 } else { 1 }, word, 1, *number, 0, *number, (size == 0) as u64, 0, 0];
                if let Some(t) = text {
                    *(p.add(64) as *mut [u32; 2]) = [size, copy.offset_from(p.add(64)) as u32];
                    (copy as *mut u32).write(size << 2);
                    core::ptr::copy_nonoverlapping(t.as_ptr(), copy.add(4), t.len());
                }
            }
            assert_eq!(sort_last_res_var(ctx, run as *mut u8, tbl.as_ptr()), 0);
            (*ctx).resume = gravity_abi::ctx::RESUME_NONE;
            let mode = sort_begin(ctx, tbl.as_ptr());
            let sketch = sketch_of(ctx, own).expect("a lookup");
            let on = !sketch.is_null() && (*sketch).on != 0;
            assert_eq!(sort_total(ctx, tbl.as_ptr(), mode as u64) as usize, rows.len());
            let mut out = Vec::new(); // alloc: Cold
            for i in 0.. {
                let mut p = sort_next(ctx, tbl.as_ptr(), mode as u64, i);
                assert!(p as i64 >= 0, "row {i}: {} {:?}", p as i64, gravity_fn::take_error().map(|e| e.message().to_owned()));
                if p.is_null() {
                    break;
                }
                if i % 97 == 5 {
                    // the sink stopped inside the row: the resume reads it again
                    sort_stop(ctx, tbl.as_ptr(), mode as u64, i + 1, 1);
                    p = sort_next(ctx, tbl.as_ptr(), mode as u64, i);
                }
                let r = &*(p as *const [u64; 9]);
                let text = (r[6] & 1 == 0).then(|| {
                    let c = r[4] as usize as *const u8;
                    core::slice::from_raw_parts(c.add(4), (c as *const u32).read() as usize / 4 - 4).to_vec() // alloc: Cold
                });
                out.push((text, r[5])); // alloc: Cold
            }
            let _ = (SORT_MODE_MERGE, &mut partials);
            FAKE.with_borrow(|f| (out, f.puts.len(), on, f.passes.first().map_or(0, Vec::len)))
        }
    }

    fn check(rows: Vec<(Option<Vec<u8>>, u64)>, bytes: usize, tbl: &[u32; 14]) -> (usize, bool, usize) {
        let (got, runs, on, aside) = sorted(&rows, bytes, tbl);
        assert_eq!(got.len(), rows.len());
        // every partition in one piece, its rows by their number
        let mut done = std::collections::HashSet::new(); // alloc: Cold
        for p in got.chunk_by(|a, b| a.0 == b.0) {
            assert!(done.insert(p[0].0.clone()), "a partition in two pieces: {:?}", p[0]);
            assert!(p.is_sorted_by_key(|r| r.1), "{p:?}");
        }
        let sort = |mut v: Vec<(Option<Vec<u8>>, u64)>| {
            v.sort();
            v
        };
        assert!(sort(got) == sort(rows), "the same rows");
        (runs, on, aside)
    }

    fn text(i: usize, pad: usize) -> Option<Vec<u8>> {
        Some([format!("key {i}").as_bytes(), &vec![b'x'; pad][..]].concat()) // alloc: Cold
    }

    #[test]
    fn rows_alone_in_their_partition_pass_and_the_others_come_ordered() {
        let (n, t) = (6000usize, table(0));
        let number = |i: usize| (i as u64).wrapping_mul(0x9e37_79b9) % 10_007;
        // all alone, but a few: NULLs, a partition of forty, and one of long texts
        let few = (0..n).map(|i| (if i % 500 == 3 { None } else if i % 150 == 0 { text(1, 9) } else if i % 900 == 7 { text(2, 700) } else { text(i + 10, i % 60) }, number(i)));
        let (runs, on, aside) = check(few.collect(), 1 << 16, &t);
        assert!(runs > 10 && on && aside == 0, "{runs} runs, {on}, {aside}");
        // every partition of two, its rows far apart: the first run sees none, and all rows are set aside in runs of their own
        let pairs = (0..n).map(|i| (text(i % (n / 2), i % 60), number(i)));
        let (runs, on, aside) = check(pairs.collect(), 1 << 16, &t);
        assert!(runs > 10 && on && aside > 5, "{runs} runs, {on}, {aside}");
        // few partitions: the first run says to order
        let (runs, on, _) = check((0..n).map(|i| (text(i % 40, 0), number(i))).collect(), 1 << 16, &t);
        assert!(runs > 3 && !on, "{runs} runs, {on}");
        // a record longer than a buffer, alone and twice
        let long = (0..900).map(|i| (text(if i == 700 { 5 } else { i }, if i % 100 == 5 || i == 700 { 20_000 } else { 30 }), number(i)));
        assert!(check(long.collect(), 1 << 16, &t).1);
        // in memory nothing is noted
        assert_eq!(check((0..50).map(|i| (text(i, 5), number(i))).collect(), 1 << 16, &t), (0, false, 0));
    }

    #[test]
    fn a_users_comparator_keeps_every_run_ordered() {
        unsafe {
            assert_eq!(keys(table(0).as_ptr()), 1);
            assert_eq!(keys(table(KFLAG_USER).as_ptr()), 0);
        }
    }
}
