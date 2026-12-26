//! Reading a few columns of a heap tuple without storing the ones before them.
use ::datum::Datum;

use crate::getattr::{deform_corrupt, tuple_data_len};
use crate::htup::HeapTupleData;
use crate::tupdesc::CompactAttribute;
use crate::tupmacs::{att_nominal_alignby, att_pointer_alignby, fetch_att};
use crate::varatt::varsize_bounded;

/// One step of a [`ColumnWalk`]: the columns `bits` (one, or a run of unread columns of one fixed length and alignment).
#[derive(Clone, Copy)]
struct Step {
    bits: u64,
    len: i16,
    align: u8,
    byval: bool,
    /// The cell this column goes to, or `UNREAD`.
    cell: u16,
}

const UNREAD: u16 = u16::MAX;

/// How the columns `cols` of a tuple are reached. The deform walks store every column up to the highest one read; this one
/// steps over an unread column, and over a run of unread columns of one fixed length by counting its null bits. A column
/// with only fixed lengths behind it, none of them padded, is found from the tuple's end.
pub struct ColumnWalk {
    steps: alloc::vec::Vec<Step>,
    /// The columns read from the tuple's end and those behind them, a step each, the tuple's last one first.
    tail: alloc::vec::Vec<Step>,
    /// The table's number of columns.
    natts: usize,
    /// The highest column read.
    last: usize,
    /// The layouts of the tuples read last (`read_all`), by a hash of their present columns.
    kept: alloc::boxed::Box<[Kept; KEPT]>,
}

/// A table's rows mostly have one of some ten sets of present columns, any two of which may ask for one place: with 8
/// places a scan of rows of five such sets worked the layouts out anew every thirty rows.
const KEPT: usize = 32;

/// One place of `ColumnWalk::kept`: the present columns of the last tuple that asked for it, and their layout once two in
/// a row had them.
#[derive(Default)]
struct Kept {
    present: u64,
    layout: Option<Layout>,
}

/// Where the columns read lie in a tuple whose present columns are known: legs of fixed-length columns, each at a constant
/// offset from its leg's start, a varlena between one leg and the next.
struct Layout {
    legs: alloc::vec::Vec<Leg>,
    reads: alloc::vec::Vec<Read>,
    nulls: alloc::vec::Vec<u16>,
    /// The columns read from the tuple's end: `at` bytes before it.
    ends: alloc::vec::Vec<Read>,
    /// The bytes of the tail's present columns.
    back: u32,
}

struct Leg {
    /// The alignment of the leg's start.
    align: u8,
    /// The varlena behind the leg's fixed-length columns: its alignment and cell.
    text: Option<(u8, u16)>,
    /// The bytes of the fixed-length columns.
    fixed: u32,
    /// The end of the leg's cells in `Layout::reads`.
    reads: u32,
}

struct Read {
    at: u32,
    len: i16,
    byval: bool,
    cell: u16,
}

impl ColumnWalk {
    /// The walk over the columns `cols` of a table with the columns `atts` (all of them: a tuple's end is its last one's).
    /// `None`: these columns are read the usual way. The null bits are read as one word, so a column past the 64th is.
    pub fn new(atts: &[CompactAttribute], cols: &[i16]) -> Option<ColumnWalk> {
        let last = cols.iter().copied().max().filter(|_| cols.iter().all(|&c| c > 0))? as usize;
        if last > atts.len().min(64) {
            return None;
        }
        let from = unpadded(atts);
        let front = cols.iter().map(|&c| c as usize).filter(|&c| c <= from).max().unwrap_or(0);
        let first = cols.iter().map(|&c| c as usize - 1).filter(|&c| c >= from).min().unwrap_or(last);
        let ends = first < last && atts.len() <= 64 && atts[front..first].iter().any(|a| a.attlen < 0);
        let (mut steps, mut tail): (alloc::vec::Vec<Step>, alloc::vec::Vec<Step>) = Default::default();
        for (i, a) in atts.iter().enumerate().take(if ends { atts.len() } else { last }) {
            if ends && (front..first).contains(&i) {
                continue;
            }
            let mut cells = (0..cols.len()).filter(|&k| cols[k] as usize == i + 1);
            let cell = cells.next().map_or(UNREAD, |k| k as u16);
            if cells.next().is_some() {
                return None; // a column read twice
            }
            if ends && i >= first {
                tail.push(Step { bits: 1 << i, len: a.attlen, align: a.attalignby, byval: a.attbyval, cell });
                continue;
            }
            match steps.last_mut() {
                // after one column of such a run the next is aligned
                Some(s) if s.cell == UNREAD && cell == UNREAD && s.len > 0 && (s.len, s.align) == (a.attlen, a.attalignby) && s.len as usize % s.align as usize == 0 => s.bits |= 1 << i,
                _ => steps.push(Step { bits: 1 << i, len: a.attlen, align: a.attalignby, byval: a.attbyval, cell }),
            }
        }
        tail.reverse();
        Some(ColumnWalk { steps, tail, natts: atts.len(), last, kept: Default::default() })
    }

    /// Whether the walk steps over enough columns to beat a slot's deform: with few of them the plain walk, its offsets
    /// cached, is as cheap.
    pub fn sparse(&self, cols: &[i16]) -> bool {
        self.last >= cols.len() + 4
    }

    /// Whether a tuple of `natts` columns lacks one of the first `upto` read ones (it is from before ADD COLUMN, and the
    /// caller knows its missing values), or has more than the table, so that its end is no column's this walk knows.
    #[inline(always)]
    fn foreign(&self, natts: usize, upto: usize) -> bool {
        natts < self.last.min(upto) || !self.tail.is_empty() && natts > self.natts
    }

    /// Gives `put` cell `k` = column `cols[k]` of `tuple`, for the columns up to `upto`, in no fixed order. `tuple` is of the
    /// descriptor the walk was made from. `false`: nothing was read (`foreign`).
    #[inline]
    pub fn read(&mut self, tuple: &HeapTupleData<'_>, upto: usize, put: impl FnMut(usize, Datum, bool)) -> bool {
        if upto < self.last {
            return self.step(tuple, upto, put);
        }
        self.read_all(tuple, put)
    }

    /// `read` a column after the other.
    #[inline]
    fn step(&self, tuple: &HeapTupleData<'_>, upto: usize, mut put: impl FnMut(usize, Datum, bool)) -> bool {
        let natts = tuple.t_data().natts() as usize;
        if self.foreign(natts, upto) {
            return false;
        }
        let (tp, data_len) = (tuple.getstruct(), tuple_data_len(tuple));
        let (reach, whole) = (low(upto), low(natts) & present(tuple, natts));
        let mut end = data_len;
        for s in &self.tail {
            let live = whole & s.bits != 0;
            if live {
                end = end.checked_sub(s.len as usize).unwrap_or_else(|| deform_corrupt());
            }
            if s.cell != UNREAD && s.bits & reach != 0 {
                // SAFETY: the column's bytes begin at `end`, inside the image, and end inside it.
                put(s.cell as usize, if live { unsafe { fetch_att(tp.add(end), s.byval, s.len as i32) } } else { Datum::null() }, !live);
            }
        }
        let present = reach & whole;
        let mut off = 0usize;
        for s in &self.steps {
            let live = present & s.bits;
            if live == 0 {
                if s.bits & reach == 0 {
                    break;
                }
                if s.cell != UNREAD {
                    put(s.cell as usize, Datum::null(), true);
                }
                continue;
            }
            if s.len > 0 {
                off = att_nominal_alignby(off, s.align);
                let end = off + if live & (live - 1) == 0 { 1 } else { live.count_ones() as usize } * s.len as usize;
                if end > data_len {
                    deform_corrupt();
                }
                if s.cell != UNREAD {
                    // SAFETY: the column's bytes end at `end`, inside the image.
                    put(s.cell as usize, unsafe { fetch_att(tp.add(off), s.byval, s.len as i32) }, false);
                }
                off = end;
                continue;
            }
            off = varlen(tp, off, data_len, s, &mut put);
        }
        true
    }

    /// `read` of all the columns. Tuples that lie one after the other mostly miss the same columns: their layout is worked
    /// out once.
    #[inline]
    pub fn read_all(&mut self, tuple: &HeapTupleData<'_>, mut put: impl FnMut(usize, Datum, bool)) -> bool {
        let natts = tuple.t_data().natts() as usize;
        if self.foreign(natts, self.last) {
            return false;
        }
        // what lies behind the last column read matters to a column found from the end alone
        let present = present(tuple, natts) & low(if self.tail.is_empty() { self.last } else { natts });
        let at = (present.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - KEPT.ilog2())) as usize;
        let k = &mut self.kept[at];
        let Some(l) = k.layout.as_ref().filter(|_| k.present == present) else {
            k.layout = if k.present == present { Layout::new(&self.steps, &self.tail, present) } else { None };
            self.kept[at].present = present;
            return self.step(tuple, usize::MAX, put);
        };
        let (tp, data_len) = (tuple.getstruct(), tuple_data_len(tuple));
        for &c in &l.nulls {
            put(c as usize, Datum::null(), true);
        }
        if l.back as usize > data_len {
            deform_corrupt();
        }
        for r in &l.ends {
            // SAFETY: `at` is at most `back`, so the column lies inside the image.
            put(r.cell as usize, unsafe { fetch_att(tp.add(data_len - r.at as usize), r.byval, r.len as i32) }, false);
        }
        let (mut off, mut reads) = (0usize, l.reads.iter());
        let mut from = 0;
        for leg in &l.legs {
            let start = att_nominal_alignby(off, leg.align);
            off = start + leg.fixed as usize;
            if off > data_len {
                deform_corrupt();
            }
            for r in reads.by_ref().take((leg.reads - from) as usize) {
                // SAFETY: the column's bytes end at or before `off`, inside the image.
                put(r.cell as usize, unsafe { fetch_att(tp.add(start + r.at as usize), r.byval, r.len as i32) }, false);
            }
            from = leg.reads;
            if let Some((align, cell)) = leg.text {
                off = varlen(tp, off, data_len, &Step { bits: 0, len: -1, align, byval: false, cell }, &mut put);
            }
        }
        true
    }
}

impl Layout {
    /// `None`: a tuple with a cstring, which `step` steps over.
    #[cold]
    fn new(steps: &[Step], tail: &[Step], present: u64) -> Option<Layout> {
        let mut l = Layout { legs: alloc::vec::Vec::new(), reads: alloc::vec::Vec::new(), nulls: alloc::vec::Vec::new(), ends: alloc::vec::Vec::new(), back: 0 };
        for s in tail {
            let live = present & s.bits != 0;
            l.back += if live { s.len as u32 } else { 0 };
            match s.cell {
                UNREAD => {}
                cell if live => l.ends.push(Read { at: l.back, len: s.len, byval: s.byval, cell }),
                cell => l.nulls.push(cell),
            }
        }
        let mut leg = Leg { align: 8, text: None, fixed: 0, reads: 0 };
        for s in steps {
            let live = (present & s.bits).count_ones();
            if live == 0 {
                if s.cell != UNREAD {
                    l.nulls.push(s.cell);
                }
                continue;
            }
            if s.len == -1 {
                leg.text = Some((s.align, s.cell));
                l.legs.push(core::mem::replace(&mut leg, Leg { align: 1, text: None, fixed: 0, reads: l.reads.len() as u32 }));
                continue;
            }
            if s.len < 0 {
                return None;
            }
            if s.align > leg.align {
                let next = Leg { align: s.align, text: None, fixed: 0, reads: leg.reads };
                let done = core::mem::replace(&mut leg, next);
                if done.fixed > 0 {
                    l.legs.push(done);
                }
            }
            let at = att_nominal_alignby(leg.fixed as usize, s.align) as u32;
            if s.cell != UNREAD {
                l.reads.push(Read { at, len: s.len, byval: s.byval, cell: s.cell });
                leg.reads += 1;
            }
            leg.fixed = at + live * s.len as u32;
        }
        l.legs.push(leg);
        Some(l)
    }
}

/// The first column (from 0) from which on `atts` have fixed lengths and lie without padding: each starts at a multiple of
/// its alignment, which is no less than those behind it, and its length keeps the next one's.
fn unpadded(atts: &[CompactAttribute]) -> usize {
    let mut most = 1u8;
    atts.iter().rposition(|a| {
        let padded = a.attlen <= 0 || a.attalignby < most || a.attlen as usize % most as usize != 0;
        most = a.attalignby;
        padded
    }).map_or(0, |i| i + 1)
}

/// The low `n` bits.
#[inline(always)]
fn low(n: usize) -> u64 {
    if n < 64 { (1 << n) - 1 } else { u64::MAX }
}

/// The tuple's present columns, a bit each; every bit where it has no null bitmap.
#[inline]
fn present(tuple: &HeapTupleData<'_>, natts: usize) -> u64 {
    if !tuple.has_nulls() {
        return u64::MAX;
    }
    // one load whatever the bitmap's length, its last byte the word's highest: a copy into a zeroed word is read back
    // before its short stores have ended, which waits for them
    let n = natts.div_ceil(8).clamp(1, 8);
    // SAFETY: the null bitmap has `n` bytes at least, and lies behind the 23 bytes of the tuple's header.
    u64::from_le(unsafe { tuple.bits_ptr().add(n).sub(8).cast::<u64>().read_unaligned() }) >> (64 - 8 * n)
}

/// Steps over the varlena or cstring `s` at `off`, its cell given to `put` if it is read: the offset behind it.
#[inline(always)]
fn varlen(tp: *const u8, off: usize, data_len: usize, s: &Step, put: &mut impl FnMut(usize, Datum, bool)) -> usize {
    if off >= data_len {
        deform_corrupt();
    }
    // SAFETY: `off` is inside the image, before and (checked again) after the alignment; a string's end is looked for
    // inside it only.
    unsafe {
        let off = if s.len == -1 { att_pointer_alignby(off, s.align, -1, tp.add(off)) } else { att_nominal_alignby(off, s.align) };
        if off >= data_len {
            deform_corrupt();
        }
        let rest = core::slice::from_raw_parts(tp.add(off), data_len - off);
        if s.cell != UNREAD {
            put(s.cell as usize, Datum::from_usize(rest.as_ptr() as usize), false);
        }
        let len = if s.len == -1 { varsize_bounded(rest.as_ptr(), rest.len()) } else { rest.iter().position(|&b| b == 0).map(|n| n + 1) };
        off + len.unwrap_or_else(|| deform_corrupt())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::getattr::heap_deform_tuple_prefix_atts;
    use crate::htup::{HeapTupleHeaderData, SizeofHeapTupleHeader, HEAP_HASNULL};
    use crate::itemptr::ItemPointerData;
    use alloc::vec::Vec;
    use core::cell::Cell;

    fn att(attlen: i16, attbyval: bool, attalignby: u8) -> CompactAttribute {
        CompactAttribute { attcacheoff: Cell::new(-1), attlen, attbyval, attispackable: attlen < 0, atthasmissing: false, attisdropped: false, attgenerated: false, attnullability: 0, attalignby }
    }

    /// A tuple image of `natts` columns: header, null bitmap (`bitmap`: one), data.
    fn image(natts: usize, bitmap: Option<[u8; 8]>, data: &[u8]) -> (Vec<u64>, u32) {
        let hoff = (SizeofHeapTupleHeader + bitmap.map_or(0, |_| natts.div_ceil(8))).next_multiple_of(8);
        let mut words = alloc::vec![0u64; (hoff + data.len()).div_ceil(8) + 1];
        let base = words.as_mut_ptr().cast::<u8>();
        // SAFETY: `words` is 8-aligned and holds the header, the bitmap and the data.
        unsafe {
            let hdr = base.cast::<HeapTupleHeaderData>();
            (*hdr).t_infomask2 = natts as u16;
            (*hdr).t_infomask = if bitmap.is_some() { HEAP_HASNULL } else { 0 };
            (*hdr).t_hoff = hoff as u8;
            if let Some(b) = bitmap {
                core::ptr::copy_nonoverlapping(b.as_ptr(), base.add(SizeofHeapTupleHeader), natts.div_ceil(8));
            }
            core::ptr::copy_nonoverlapping(data.as_ptr(), base.add(hoff), data.len());
        }
        (words, (hoff + data.len()) as u32)
    }

    // Every subset of columns read by the walk is what the full deform stores, over random layouts and null patterns.
    #[test]
    fn a_column_walk_reads_what_the_deform_stores() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut rnd = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let kinds = [(4i16, true, 4u8), (4, true, 4), (4, true, 4), (2, true, 2), (8, true, 8), (1, true, 1), (16, false, 1), (12, false, 4), (-1, false, 4), (-1, false, 8), (-2, false, 1)];
        let (mut walks, mut laid, mut ends) = (0, 0, 0);
        // every other case without a cstring, whose tuples have no layout
        for case in 0..4000 {
            let natts = 6 + rnd(58) as usize;
            let mut atts: Vec<_> = (0..natts).map(|_| kinds[rnd(kinds.len() as u64 - case % 2) as usize]).map(|k| att(k.0, k.1, k.2)).collect();
            // every third with up to eight fixed lengths at the end, padded or not
            for a in atts.iter_mut().rev().take(if case % 3 == 0 { rnd(9) as usize } else { 0 }) {
                let k = kinds[rnd(8) as usize];
                *a = att(k.0, k.1, k.2);
            }
            let (mut bitmap, nulls, mut data) = ([0u8; 8], rnd(3), Vec::new()); // nulls 0: no null bitmap
            // every fifth tuple may be from before the table's last columns
            let stored = natts - if case % 5 == 0 { rnd(4) as usize } else { 0 };
            for (i, a) in atts.iter().enumerate().take(stored) {
                if rnd(4) < nulls {
                    continue;
                }
                bitmap[i / 8] |= 1 << (i % 8);
                let short = a.attlen == -1 && rnd(2) == 0;
                while !short && data.len() % a.attalignby as usize != 0 {
                    data.push(0);
                }
                let n = rnd(9) as usize;
                match a.attlen {
                    -1 if short => data.push((((n + 1) << 1) | 1) as u8),
                    -1 => data.extend(((n as u32 + 4) << 2).to_le_bytes()),
                    _ => {}
                }
                match a.attlen {
                    -1 | -2 => data.extend((0..n).map(|_| 1 + rnd(200) as u8)),
                    l => data.extend((0..l).map(|_| rnd(256) as u8)),
                }
                if a.attlen == -2 {
                    data.push(0);
                }
            }
            let (img, len) = image(stored, (nulls > 0).then_some(bitmap), &data);
            // SAFETY: the crafted image, alive for the case.
            let tuple = unsafe { HeapTupleData::from_raw_parts(img.as_ptr().cast(), len, ItemPointerData::invalid(), 0) };
            let (mut values, mut isnull) = (alloc::vec![Datum::null(); natts], alloc::vec![false; natts]);
            heap_deform_tuple_prefix_atts(&tuple, &atts, &mut values, &mut isnull, natts);
            let mut cols: Vec<i16> = (1..=natts as i16).filter(|_| rnd(5) == 0).collect();
            for i in 0..cols.len() {
                let j = rnd(cols.len() as u64) as usize;
                cols.swap(i, j);
            }
            let Some(mut walk) = ColumnWalk::new(&atts, &cols) else { continue };
            if walk.last > stored {
                assert!(!walk.read(&tuple, usize::MAX, |_, _, _| panic!("read")), "case {case}");
                continue;
            }
            walks += 1;
            ends += !walk.tail.is_empty() as usize;
            for upto in [usize::MAX, natts, 1 + rnd(natts as u64) as usize] {
                let mut seen = 0;
                assert!(walk.step(&tuple, upto, |k, v, null| {
                    let c = cols[k] as usize - 1;
                    assert!(null == isnull[c] && (null || v.as_u64() == values[c].as_u64()), "case {case} column {c}");
                    seen += 1;
                }));
                assert_eq!(seen, cols.iter().filter(|&&c| c as usize <= upto).count(), "case {case} upto {upto}");
            }
            // the first two by `step`, the rest by the layout
            for turn in 0..4 {
                let mut seen = 0u64;
                assert!(walk.read_all(&tuple, |k, v, null| {
                    let c = cols[k] as usize - 1;
                    assert!(null == isnull[c] && (null || v.as_u64() == values[c].as_u64()), "case {case} turn {turn} column {c}");
                    assert!(seen & 1 << k == 0, "case {case} turn {turn} column {c} twice");
                    seen |= 1 << k;
                }));
                assert_eq!(seen.count_ones() as usize, cols.len(), "case {case} turn {turn}");
            }
            laid += walk.kept.iter().filter(|k| k.layout.is_some()).count();
        }
        assert!(walks > 2000 && laid > 1500 && ends > 200, "{walks} {laid} {ends}");
    }

    #[test]
    fn a_column_walk_leaves_these_to_the_deform() {
        let atts: Vec<_> = (0..70).map(|_| att(4, true, 4)).collect();
        for cols in [&[][..], &[-1, 9], &[9, 9], &[65], &[1601]] {
            assert!(ColumnWalk::new(&atts, cols).is_none(), "{cols:?}");
        }
        assert!(!ColumnWalk::new(&atts, &[1, 2, 5]).unwrap().sparse(&[1, 2, 5]));
        assert!(ColumnWalk::new(&atts, &[1, 2, 7]).unwrap().sparse(&[1, 2, 7]));
        let mut walk = ColumnWalk::new(&atts, &[9]).unwrap();
        assert_eq!(walk.steps.len(), 2, "eight columns stepped over at once");
        let (img, len) = image(8, None, &[0; 32]);
        // SAFETY: the crafted image, alive for the test.
        let narrow = unsafe { HeapTupleData::from_raw_parts(img.as_ptr().cast(), len, ItemPointerData::invalid(), 0) };
        assert!(!walk.step(&narrow, usize::MAX, |_, _, _| panic!("read")), "a tuple from before ADD COLUMN");
        assert!(!walk.read_all(&narrow, |_, _, _| panic!("read")), "a tuple from before ADD COLUMN");
    }

    #[test]
    #[should_panic]
    fn a_column_walk_is_bounded_by_the_tuple() {
        let atts: Vec<_> = (0..9).map(|_| att(4, true, 4)).collect();
        let (img, len) = image(9, None, &[0; 36]);
        // SAFETY: the crafted image is longer than the length given.
        let short = unsafe { HeapTupleData::from_raw_parts(img.as_ptr().cast(), len - 2, ItemPointerData::invalid(), 0) };
        ColumnWalk::new(&atts, &[9]).unwrap().step(&short, usize::MAX, |_, _, _| {});
    }

    #[test]
    #[should_panic]
    fn a_kept_layout_is_bounded_by_the_tuple() {
        let atts: Vec<_> = (0..9).map(|_| att(4, true, 4)).collect();
        let (img, len) = image(9, None, &[0; 36]);
        // SAFETY: the crafted image, and one longer than the length given.
        let [whole, short] = [len, len - 2].map(|n| unsafe { HeapTupleData::from_raw_parts(img.as_ptr().cast(), n, ItemPointerData::invalid(), 0) });
        let mut walk = ColumnWalk::new(&atts, &[9]).unwrap();
        for _ in 0..3 {
            if std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| walk.read_all(&whole, |_, _, _| {}))).is_err() {
                return;
            }
        }
        assert!(walk.kept.iter().any(|k| k.layout.is_some()));
        walk.read_all(&short, |_, _, _| {});
    }
}
