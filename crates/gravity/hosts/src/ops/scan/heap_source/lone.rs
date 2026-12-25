//! Rows a heap range leaves out (`SiteDesc::lone`, planner lone_rows.rs): a row whose boolean column holds the wanted value and
//! whose key no other visible row of the table has. Such a row fails a test above a window, so neither the joins, the sort nor
//! the window need it.
//!
//! The first claim of a serial bind reads the table once before it hands a page on, and notes every row's key in a sketch of
//! two-bit cells (none, one, many), as the sort of such a window does (kernels sort/raw/apart.rs). The sketch errs one way: a
//! key that stands alone may read as repeated, never the reverse. Every row of the table's snapshot is noted, those the plan's
//! filters drop too, which errs the same way.
//!
//! The source hands every row on where the first pass would not pay or cannot tell: a worker's bind, a claim of a part, a
//! serializable read, a relation set, a small table, a key stored compressed or out of line, or fewer than half the rows left out.
use super::*;

/// Below this many blocks the rows are sorted sooner than read twice.
pub const MIN_BLOCKS: BlockNumber = 128;
/// The first pass looks after this part of the table whether it pays.
const LOOK: BlockNumber = 16;

/// What the site leaves out: `rows` reads the tested column, then the key's columns.
pub struct LoneRecipe {
    rows: RangeRecipe,
    wanted: bool,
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
        Ok(LoneRecipe { rows: RangeRecipe::from_plan_byref(heap, &attnos, &byref)?, wanted: *wanted != 0 })
    }
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    /// Every row is handed on.
    Off,
    /// Bound; no page read yet.
    Waits,
    On,
}

pub struct Lone {
    recipe: Arc<LoneRecipe>,
    state: State,
    cells: Vec<u64>,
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
            cells: Vec::new(),
            lanes: vec![0; natts * PAGE_ROWS],                   // alloc: Node
            valid: vec![0; natts * PAGE_VALIDITY_WORDS],         // alloc: Node
            vals: vec![datum::Datum::from_u64(0); want],         // alloc: Node
            nulls: vec![false; want],                            // alloc: Node
            walk,
            recipe,
        }
    }

    /// A bind (`may`: this one may leave rows out) or an unbind (false).
    pub(super) fn bind(&mut self, may: bool) {
        self.state = if may { State::Waits } else { State::Off };
        self.cells = Vec::new();
    }

    pub(super) fn waits(&self) -> bool {
        self.state == State::Waits
    }

    pub(super) fn on(&self) -> bool {
        self.state == State::On
    }

    pub(super) fn kept_bytes(&self) -> usize {
        use gravity_driver::vec_bytes as v;
        v(&self.cells) + v(&self.lanes) + v(&self.valid) + v(&self.vals) + v(&self.nulls)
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
        let Some(keys) = gravity_dict::fp::keys() else { return Ok(vis.len()) };
        self.deform(&page, blk, vis)?;
        let mut kept = 0;
        // bounded("small-fixed: one page's visible rows, at most PAGE_ROWS")
        for r in 0..vis.len() {
            let alone = self.wanted(r)
                && self.hash(keys, r).is_some_and(|h| {
                    let (w, m) = cells(self.cells.len(), h);
                    self.cells[w] & m << 1 != m << 1
                });
            vis[kept] = vis[r];
            kept += !alone as usize;
        }
        Ok(kept)
    }
}

impl<S: SampleFilter> HeapRangeSource<S> {
    /// The first pass, before the bind's first page.
    #[cold]
    #[inline(never)]
    pub(super) fn find_lone(&mut self, snapshot: &SnapshotData<'_>) -> PgResult<()> {
        let Some(mut l) = self.lone.take() else { return Ok(()) };
        l.state = State::Off;
        // a claim of a part: other claims are other sources'
        if self.block == 0 && self.hi >= self.nblocks as u64 {
            // the pass counts no tuple and no block: PostgreSQL's plan reads the table once
            let counts = (self.stats.take(), self.blocks_fetched, self.recent);
            let pays = self.note_keys(&mut l, snapshot);
            (self.stats, self.blocks_fetched, self.recent) = counts;
            self.unpin()?;
            (self.block, self.guess) = (0, 0);
            if pays? {
                l.state = State::On;
                fires::fire("scan.lone_rows");
            } else {
                l.cells = Vec::new();
            }
        }
        self.lone = Some(l);
        Ok(())
    }

    /// Every visible row's key noted; false where the pass does not pay or cannot tell.
    fn note_keys(&mut self, l: &mut Lone, snapshot: &SnapshotData<'_>) -> PgResult<bool> {
        crate::dict::text_hosts::fp_seed(); // drawn by the process's first user
        let Some(keys) = gravity_dict::fp::keys() else { return Ok(false) };
        let mut words = 0;
        let mut step = cancelpoll::step("heap_source note_keys: a page of the first pass");
        let (mut rows, mut out) = (0u64, 0u64);
        for blk in 0..self.nblocks {
            if blk == self.nblocks / LOOK && 2 * out < rows {
                return Ok(false);
            }
            self.block = blk as u64;
            let buf = self.read_block(blk)?;
            if let Some(rel) = self.rel.as_deref() {
                pruneheap_seams::heap_page_prune_opt::call(rel, buf)?;
            }
            lock_buffer::call(buf, BUFFER_LOCK_SHARE)?;
            let walked = collect_visible(buf, blk, self.recipe.heap, l.recipe.rows.want, snapshot, &mut self.vis, None);
            lock_buffer::call(buf, BUFFER_LOCK_UNLOCK)?;
            let nvis = walked?.0;
            if words == 0 {
                // eight cells a row, by the rows of the first page: few keys meet by chance in both their cells
                words = (self.nblocks as usize * (nvis / 4).max(8)).next_power_of_two().min(1 << 23);
                l.cells = vec![0; words]; // alloc: Exec
            }
            l.deform(&raw::pinned_page(buf), blk, &self.vis[..nvis])?;
            // bounded("small-fixed: one page's visible rows, at most PAGE_ROWS")
            for r in 0..nvis {
                let Some(h) = l.hash(keys, r) else { return Ok(false) };
                let (w, m) = cells(words, h);
                let at = &mut l.cells[w];
                let again = *at & m;
                *at |= m | again << 1;
                out += (again != m && l.wanted(r)) as u64;
            }
            rows += nvis as u64;
            self.buf = None;
            release_buffer::call(buf)?;
            step.tick().map_err(|_| err(WALK_CANCELED))?;
        }
        Ok(2 * out >= rows)
    }
}

#[cfg(test)]
mod tests {
    /// A key noted once reads as alone in one of its two cells unless both were taken; noted twice it never does.
    #[test]
    fn a_repeated_key_never_reads_as_alone() {
        let (words, n) = (1 << 12, 20_000u64);
        let mut at = vec![0u64; words];
        let hash = |k: u64| super::mix(super::mix(0, k), 7);
        let keys = || (0..n).chain((0..n).filter(|k| k % 10 == 0));
        for k in keys() {
            let (w, m) = super::cells(words, hash(k));
            at[w] |= m | (at[w] & m) << 1;
        }
        let alone = |k: u64| {
            let (w, m) = super::cells(words, hash(k));
            at[w] & m << 1 != m << 1
        };
        assert!((0..n).filter(|k| k % 10 == 0).all(|k| !alone(k)));
        assert!((0..n).filter(|k| k % 10 != 0 && alone(*k)).count() as u64 > n * 7 / 10);
    }
}
