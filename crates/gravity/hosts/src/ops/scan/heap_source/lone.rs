//! Rows a heap range leaves out (`SiteDesc::lone`, planner lone_rows.rs): a row whose boolean column holds the wanted value and
//! whose key no other visible row of the table has. Such a row fails a test above a window, so neither the joins, the sort nor
//! the window need it.
//!
//! A run's sources read the table once before they hand a page on, and note every row's key in one sketch of two-bit cells
//! (none, one, many), as the sort of such a window does (kernels sort/raw/apart.rs). The sketch errs one way: a key that
//! stands alone may read as repeated, never the reverse. Every row of the table's snapshot is noted, those the plan's filters
//! drop too, which errs the same way.
//!
//! The workers of a run share the pass by chunks of blocks, and each waits for the last chunk before its own claims go on:
//! until then a key noted once may still repeat. The sketch lies with the site's recipe under the run's snapshot; the leader's
//! bind and unbind take it away, and a source that finds another run's there hands every row on.
//!
//! The pass keeps each row's hash, up to [`KEPT`] rows. At its end the few that seem repeated are sorted, which tells the
//! keys that truly are, and the second walk is told each block's rows to hand on ([`Rest`]): it reads no block without one and
//! works no key out again. A larger table's rows are looked up in the sketch as they come.
//!
//! The source hands every row on too where the first pass would not pay or cannot tell: a serializable read, a relation set, a
//! small table, a key stored compressed or out of line, or fewer than half the rows left out.
use super::*;
use pgsync::{Condvar, Mutex, OnceLock};
use std::sync::atomic::AtomicU8;

/// Below this many blocks the rows are sorted sooner than read twice.
pub const MIN_BLOCKS: BlockNumber = 128;
/// The first pass looks after this part of the table whether it pays.
const LOOK: u64 = 16;
/// The blocks one source notes at a time.
const CHUNK: u64 = 32;

/// The rows of a run whose hashes are kept: 64 MiB of them.
const KEPT: u64 = 1 << 24;
/// A kept hash: the bits `cells` reads of a sketch of up to `KEPT_WORDS` words, and above them whether the column holds the
/// wanted value.
const KEY: u32 = !WANTED;
const WANTED: u32 = 1 << 31;
const KEPT_WORDS: usize = 1 << 21;

const RUNNING: u8 = 0;
/// Every block is noted and the pass pays.
const PAYS: u8 = 1;
/// The pass does not pay, cannot tell or failed.
const NOT: u8 = 2;

/// The visible rows of the blocks from `from` on: their kept hashes, and where each block's end.
struct Noted {
    from: u64,
    hashes: Vec<u32>,
    ends: Vec<u32>,
}

/// The rows handed on, by their places among their block's visible rows.
pub(super) struct Rest {
    /// Of each block: where its rows end in `rows`, and its visible rows.
    blocks: Vec<(u32, u16)>,
    rows: Vec<u16>,
}

impl Rest {
    fn of(&self, block: u64) -> &[u16] {
        let from = block.checked_sub(1).map_or(0, |b| self.blocks[b as usize].0);
        &self.rows[from as usize..self.blocks[block as usize].0 as usize]
    }

    /// The first run of blocks in `block..hi` with rows to hand on, `hi` and `hi` without one, and the visible rows of the
    /// blocks before it.
    pub(super) fn run(&self, block: u64, hi: u64) -> (u64, u64, u64) {
        let (mut from, mut seen) = (block, 0);
        // bounded("one claim's blocks, two loads each")
        while from < hi && self.of(from).is_empty() {
            seen += self.blocks[from as usize].1 as u64;
            from += 1;
        }
        let mut to = from;
        // bounded("one combined read's blocks, two loads each")
        while to < hi && to - from < CHUNK && !self.of(to).is_empty() {
            to += 1;
        }
        (from, to, seen)
    }
}

/// One run's keys, noted by all its sources.
struct Sketch {
    cells: Vec<AtomicU64>,
    /// The chunks' kept hashes until the pass ends, and what it found by them.
    kept: Mutex<Vec<Noted>>,
    rest: OnceLock<Rest>,
    nblocks: u64,
    /// The next block nobody took, and the blocks noted.
    next: AtomicU64,
    noted: AtomicU64,
    /// The rows noted, and those that seemed alone and wanted when they were.
    rows: AtomicU64,
    out: AtomicU64,
    state: AtomicU8,
    done: Mutex<()>,
    woken: Condvar,
}

impl Sketch {
    fn new(nblocks: u64, first_page: usize) -> Sketch {
        // eight cells a row, by the rows of the first page: few keys meet by chance in both their cells
        let words = (nblocks as usize * (first_page / 4).max(8)).next_power_of_two().min(1 << 23);
        let zero = || AtomicU64::new(0);
        let cells = core::iter::repeat_with(zero).take(words).collect(); // alloc: Exec
        let kept = Mutex::new(Vec::new()); // alloc: Exec
        Sketch { cells, kept, rest: OnceLock::new(), nblocks, next: zero(), noted: zero(), rows: zero(), out: zero(), state: AtomicU8::new(RUNNING), done: Mutex::new(()), woken: Condvar::new() }
    }

    fn state(&self) -> u8 {
        self.state.load(Ordering::Acquire)
    }

    fn end(&self, state: u8) {
        let _g = pgsync::lock(&self.done);
        let _ = self.state.compare_exchange(RUNNING, state, Ordering::AcqRel, Ordering::Acquire);
        self.woken.notify_all();
    }

    /// The word `note` writes for `h`, hinted ahead of it: a locked write lets no two misses overlap.
    #[inline(always)]
    fn hint(&self, h: u64) {
        gravity_abi::breaker::prefetch_read(&raw const self.cells[cells(self.cells.len(), h).0] as *const u8);
    }

    /// `h` noted; whether its key seems alone so far.
    #[inline(always)]
    fn note(&self, h: u64) -> bool {
        let (w, m) = cells(self.cells.len(), h);
        let again = self.cells[w].fetch_or(m, Ordering::Relaxed) & m;
        if again != 0 {
            self.cells[w].fetch_or(again << 1, Ordering::Relaxed);
        }
        again != m
    }

    #[inline(always)]
    fn alone(&self, h: u64) -> bool {
        let (w, m) = cells(self.cells.len(), h);
        self.cells[w].load(Ordering::Relaxed) & m << 1 != m << 1
    }

    fn keeps(&self) -> bool {
        self.cells.len() <= KEPT_WORDS && self.rows.load(Ordering::Relaxed) < KEPT
    }

    /// `rest` found, unless a chunk's hashes were not kept or the statement is canceled.
    fn settle(&self) {
        let mut parts = core::mem::take(&mut *pgsync::lock(&self.kept));
        if parts.iter().map(|p| p.ends.len() as u64).sum::<u64>() != self.nblocks {
            return;
        }
        parts.sort_unstable_by_key(|p| p.from);
        let mut seem = Vec::new(); // alloc: Exec
        // bounded("the kept hashes, at most KEPT, polled by chunk")
        for p in &parts {
            if cancelpoll::canceled() {
                return;
            }
            seem.extend(p.hashes.iter().map(|x| x & KEY).filter(|&x| !self.alone(x as u64)));
        }
        seem.sort_unstable();
        let repeated: Vec<u32> = seem.chunk_by(|a, b| a == b).filter(|c| c.len() > 1).map(|c| c[0]).collect(); // alloc: Exec
        let mut rest = Rest { blocks: Vec::with_capacity(self.nblocks as usize), rows: Vec::new() }; // alloc: Exec
        // bounded("the kept hashes, at most KEPT, polled by chunk")
        for p in &parts {
            if cancelpoll::canceled() {
                return;
            }
            let mut from = 0;
            // bounded("small-fixed: one chunk's blocks")
            for &end in &p.ends {
                let rows = &p.hashes[from..end as usize];
                let needed = |x: u32| x & WANTED == 0 || !self.alone((x & KEY) as u64) && repeated.binary_search(&(x & KEY)).is_ok();
                rest.rows.extend((0u16..).zip(rows).filter(|&(_, &x)| needed(x)).map(|(i, _)| i));
                rest.blocks.push((rest.rows.len() as u32, rows.len() as u16));
                from = end as usize;
            }
        }
        let _ = self.rest.set(rest);
    }

    /// `n` blocks more are noted, their hashes `part` if kept: the pass goes on, or ends.
    fn add(&self, n: u64, rows: u64, out: u64, part: Option<Noted>) {
        if let Some(part) = part {
            pgsync::lock(&self.kept).push(part); // alloc: Exec
        }
        let rows = self.rows.fetch_add(rows, Ordering::Relaxed) + rows;
        let out = self.out.fetch_add(out, Ordering::Relaxed) + out;
        let before = self.noted.fetch_add(n, Ordering::AcqRel);
        let (look, now) = (self.nblocks / LOOK, before + n);
        if now == self.nblocks {
            let pays = 2 * self.out.load(Ordering::Relaxed) >= self.rows.load(Ordering::Relaxed);
            if pays {
                self.settle();
            }
            self.end(if pays { PAYS } else { NOT });
        } else if before < look && look <= now && 2 * out < rows {
            self.end(NOT);
        }
    }
}

/// The pass given up if its holder leaves with a chunk half noted.
struct Noting<'a>(&'a Sketch);

impl Drop for Noting<'_> {
    fn drop(&mut self) {
        self.0.end(NOT);
    }
}

/// What the site leaves out: `rows` reads the tested column, then the key's columns.
pub struct LoneRecipe {
    rows: RangeRecipe,
    wanted: bool,
    /// The sketch of the run under way and its snapshot.
    run: Mutex<Option<(usize, Arc<Sketch>)>>,
}

impl LoneRecipe {
    /// `lone`: `[column, wanted value, key columns..]` (`SiteDesc::lone`).
    pub fn from_plan(heap: &Relation<'_>, lone: &[i16]) -> PgResult<LoneRecipe> {
        let [column, wanted, keys @ ..] = lone else { return Err(err("gravity: a scan's lone rows without a column")) };
        let attnos: Vec<i16> = core::iter::once(*column).chain(keys.iter().copied()).collect(); // alloc: Program
        let mut byref = vec![0u64; attnos.len().div_ceil(64)]; // alloc: Program
        for (k, &a) in attnos.iter().enumerate() {
            let byval = heap.rd_att.compact_attrs.get((a as usize).wrapping_sub(1)).is_some_and(|c| c.attbyval);
            byref[k / 64] |= (!byval as u64) << (k % 64);
        }
        Ok(LoneRecipe { rows: RangeRecipe::from_plan_byref(heap, &attnos, &byref)?, wanted: *wanted != 0, run: Mutex::new(None) })
    }
}

enum State {
    /// Every row is handed on.
    Off,
    /// Bound; no page read yet.
    Waits,
    On(Arc<Sketch>),
}

pub struct Lone {
    recipe: Arc<LoneRecipe>,
    state: State,
    lanes: Vec<u64>,
    valid: Vec<u64>,
    vals: Vec<datum::Datum>,
    nulls: Vec<bool>,
    walk: Option<types_tuple::ColumnWalk>,
}

/// A row's place in the sketch: its word and the low bits of its two cells.
#[inline(always)]
fn cells(words: usize, h: u64) -> (usize, u64) {
    ((h >> 10) as usize & (words - 1), 1 << ((h & 31) * 2) | 1 << ((h >> 5 & 31) * 2))
}

#[inline(always)]
fn mix(h: u64, word: u64) -> u64 {
    let x = (h ^ word) as u128 * 0x9e37_79b9_7f4a_7c15;
    x as u64 ^ (x >> 64) as u64
}

impl Lone {
    pub(super) fn new(recipe: Arc<LoneRecipe>) -> Lone {
        let r = &recipe.rows;
        let walk = types_tuple::ColumnWalk::new(&r.atts, &r.attnos).filter(|w| w.sparse(&r.attnos));
        let (natts, want) = (r.natts, r.want);
        Lone {
            state: State::Off,
            lanes: vec![0; natts * PAGE_ROWS],                   // alloc: Node
            valid: vec![0; natts * PAGE_VALIDITY_WORDS],         // alloc: Node
            vals: vec![datum::Datum::from_u64(0); want],         // alloc: Node
            nulls: vec![false; want],                            // alloc: Node
            walk,
            recipe,
        }
    }

    /// A bind (`may`: this one may leave rows out) or an unbind (false); the leader's is the run's begin or end.
    pub(super) fn bind(&mut self, may: bool, leader: bool) {
        self.state = if may { State::Waits } else { State::Off };
        if leader {
            *pgsync::lock(&self.recipe.run) = None;
        }
    }

    pub(super) fn waits(&self) -> bool {
        matches!(self.state, State::Waits)
    }

    pub(super) fn on(&self) -> bool {
        matches!(self.state, State::On(_))
    }

    pub(super) fn rest(&self) -> Option<&Rest> {
        match &self.state {
            State::On(sketch) => sketch.rest.get(),
            _ => None,
        }
    }

    pub(super) fn kept_bytes(&self) -> usize {
        use gravity_driver::vec_bytes as v;
        v(&self.lanes) + v(&self.valid) + v(&self.vals) + v(&self.nulls)
    }

    /// The rows `vis` of the pinned page into this source's own lanes.
    fn deform(&mut self, page: &PageRef<'_>, blk: BlockNumber, vis: &[u16]) -> PgResult<()> {
        let r = &self.recipe.rows;
        self.valid.fill(0);
        let shape = Shape { heap: r.heap, atts: &r.atts[..], missing: &r.missing[..], attnos: &r.attnos[..], walk: self.walk.as_ref() };
        let mut out = Lanes { lanes: &mut self.lanes, valid: &mut self.valid, vals: &mut self.vals, nulls: &mut self.nulls };
        raw::deform_page(page, blk, &shape, &mut out, vis, None, r.want)
    }

    /// Lane `k` of row `r`; `None`: NULL.
    #[inline(always)]
    fn word(&self, k: usize, r: usize) -> Option<u64> {
        (self.valid[k * PAGE_VALIDITY_WORDS + r / 64] >> (r % 64) & 1 != 0).then(|| self.lanes[k * PAGE_ROWS + r])
    }

    /// The hash of row `r`'s key; `None`: its bytes are not on the page as they are.
    #[inline(always)]
    fn hash(&self, keys: gravity_dict::fp::Keys, r: usize) -> Option<u64> {
        let rows = &self.recipe.rows;
        let mut h = 0u64;
        for k in 1..rows.natts {
            let att = &rows.atts[rows.attnos[k] as usize - 1];
            h = match self.word(k, r) {
                None => mix(!h, 0x5bd1_e995),
                Some(w) if att.attbyval => mix(h, w & (u64::MAX >> (64 - 8 * att.attlen as u32))),
                Some(p) => {
                    // a lane of the page's rows, by reference, valid (`word`) and the page pinned
                    let b = raw::key_bytes(att.attlen, p as *const u8)?;
                    match <&[u8; 16]>::try_from(b) {
                        Ok(b) => {
                            let w = u128::from_ne_bytes(*b);
                            mix(mix(h, w as u64), (w >> 64) as u64)
                        }
                        Err(_) => mix(h, keys.fp_bytes(b)[0]),
                    }
                }
            };
        }
        Some(h)
    }

    fn wanted(&self, r: usize) -> bool {
        self.word(0, r).is_some_and(|w| (w & 0xff != 0) == self.recipe.wanted)
    }

    /// The offsets of `vis` whose rows are handed on, to its front; their number.
    pub(super) fn thin(&mut self, page: PageRef<'_>, blk: BlockNumber, vis: &mut [u16]) -> PgResult<usize> {
        let State::On(sketch) = &self.state else { return Ok(vis.len()) };
        let sketch = Arc::clone(sketch);
        if let Some(rest) = sketch.rest.get() {
            if rest.blocks[blk as usize].1 as usize != vis.len() {
                return Ok(vis.len());
            }
            let rows = rest.of(blk as u64);
            // bounded("small-fixed: one page's visible rows, at most PAGE_ROWS")
            for (k, &i) in rows.iter().enumerate() {
                vis[k] = vis[i as usize];
            }
            return Ok(rows.len());
        }
        let Some(keys) = gravity_dict::fp::keys() else { return Ok(vis.len()) };
        self.deform(&page, blk, vis)?;
        let mut kept = 0;
        // bounded("small-fixed: one page's visible rows, at most PAGE_ROWS")
        for r in 0..vis.len() {
            let alone = self.wanted(r) && self.hash(keys, r).is_some_and(|h| sketch.alone(h));
            vis[kept] = vis[r];
            kept += !alone as usize;
        }
        Ok(kept)
    }
}

impl<S: SampleFilter> HeapRangeSource<S> {
    /// This source's part of the first pass, before the bind's first page.
    #[cold]
    #[inline(never)]
    pub(super) fn find_lone(&mut self, snapshot: &SnapshotData<'_>) -> PgResult<()> {
        let Some(mut l) = self.lone.take() else { return Ok(()) };
        l.state = State::Off;
        // the pass counts no tuple and no block: PostgreSQL's plan reads the table once
        let counts = (self.stats.take(), self.blocks_fetched, self.recent);
        let at = (self.block, self.hi, self.guess);
        let sketch = self.note_keys(&mut l, snapshot);
        (self.stats, self.blocks_fetched, self.recent) = counts;
        (self.block, self.hi, self.guess) = at;
        self.unpin()?;
        if let Some(sketch) = sketch? {
            l.state = State::On(sketch);
            fires::fire_shared("scan.lone_rows");
        }
        self.lone = Some(l);
        Ok(())
    }

    /// The run's sketch once every visible row's key is in it; `None` where the pass does not pay or cannot tell.
    fn note_keys(&mut self, l: &mut Lone, snapshot: &SnapshotData<'_>) -> PgResult<Option<Arc<Sketch>>> {
        crate::dict::text_hosts::fp_seed(); // drawn by the process's first user
        let Some(keys) = gravity_dict::fp::keys() else { return Ok(None) };
        let recipe = Arc::clone(&l.recipe);
        let key = snapshot as *const SnapshotData<'_> as usize;
        let sketch = {
            let mut run = pgsync::lock(&recipe.run);
            match &*run {
                Some((k, s)) if *k == key => Arc::clone(s),
                Some(_) => return Ok(None),
                None => {
                    self.hi = self.block + 1;
                    let rows = self.note_page(0, recipe.rows.want, snapshot)?.1;
                    let s = Arc::new(Sketch::new(self.nblocks as u64, rows)); // alloc: Exec
                    *run = Some((key, Arc::clone(&s)));
                    s
                }
            }
        };
        let mut step = cancelpoll::step("heap_source note_keys: a page of the first pass");
        while sketch.state() == RUNNING {
            let from = sketch.next.fetch_add(CHUNK, Ordering::Relaxed);
            if from >= sketch.nblocks {
                break;
            }
            let to = (from + CHUNK).min(sketch.nblocks);
            let noting = Noting(&sketch);
            self.hi = to;
            let (mut rows, mut out) = (0, 0);
            let mut hashes = [0u64; PAGE_ROWS];
            let mut part = sketch.keeps().then(|| Noted { from, hashes: Vec::new(), ends: Vec::with_capacity(CHUNK as usize) }); // alloc: Exec
            for blk in from..to {
                let (buf, nvis) = self.note_page(blk as BlockNumber, recipe.rows.want, snapshot)?;
                l.deform(&raw::pinned_page(buf), blk as BlockNumber, &self.vis[..nvis])?;
                // bounded("small-fixed: one page's visible rows, at most PAGE_ROWS")
                for (r, x) in hashes[..nvis].iter_mut().enumerate() {
                    let Some(h) = l.hash(keys, r) else { return Ok(None) };
                    sketch.hint(h);
                    *x = h;
                }
                // bounded("small-fixed: one page's visible rows, at most PAGE_ROWS")
                for (r, &h) in hashes[..nvis].iter().enumerate() {
                    let wanted = l.wanted(r);
                    out += (sketch.note(h) & wanted) as u64;
                    if let Some(p) = part.as_mut() {
                        p.hashes.push(h as u32 & KEY | if wanted { WANTED } else { 0 }); // alloc: Exec
                    }
                }
                if let Some(p) = part.as_mut() {
                    p.ends.push(p.hashes.len() as u32); // alloc: Exec
                }
                rows += nvis as u64;
                step.tick().map_err(|_| err(WALK_CANCELED))?;
            }
            core::mem::forget(noting);
            sketch.add(to - from, rows, out, part);
        }
        let mut done = pgsync::lock(&sketch.done);
        while sketch.state() == RUNNING {
            if cancelpoll::canceled() {
                return Err(err(WALK_CANCELED));
            }
            let _w = cancelpoll::waiting();
            done = sketch.woken.wait_timeout(done, core::time::Duration::from_millis(10)).unwrap_or_else(|e| e.into_inner()).0;
        }
        drop(done);
        Ok((sketch.state() == PAYS).then_some(sketch))
    }

    /// Block `blk` pinned in place of the last one and its visible rows in `vis`: the buffer and their number.
    fn note_page(&mut self, blk: BlockNumber, want: usize, snapshot: &SnapshotData<'_>) -> PgResult<(Buffer, usize)> {
        self.unpin()?;
        let buf = self.read_block(blk, self.hi)?;
        match self.rel.as_deref() {
            Some(rel) => pruneheap_seams::heap_page_prune_opt::call(rel, buf)?,
            None => self.note_prune(blk, buf),
        }
        lock_buffer::call(buf, BUFFER_LOCK_SHARE)?;
        let walked = collect_visible(buf, blk, self.recipe.heap, want, snapshot, &mut self.vis, None);
        lock_buffer::call(buf, BUFFER_LOCK_UNLOCK)?;
        if !self.local && blk as u64 + 1 < self.hi {
            raw::hint_next(buf);
        }
        Ok((buf, walked?.0))
    }
}

#[cfg(test)]
mod tests {
    /// A key noted once reads as alone in one of its two cells unless both were taken; noted twice it never does.
    #[test]
    fn a_repeated_key_never_reads_as_alone() {
        let n = 20_000u64;
        let at = super::Sketch::new(256, 64);
        let hash = |k: u64| super::mix(super::mix(0, k), 7);
        (0..n).chain((0..n).filter(|k| k % 10 == 0)).for_each(|k| drop(at.note(hash(k))));
        let alone = |k: u64| at.alone(hash(k));
        assert!((0..n).filter(|k| k % 10 == 0).all(|k| !alone(k)));
        assert!((0..n).filter(|k| k % 10 != 0 && alone(*k)).count() as u64 > n * 7 / 10);
    }
}
