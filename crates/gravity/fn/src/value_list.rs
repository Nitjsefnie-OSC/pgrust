//! A list of float8 values in a group's record (road `agg.value_list`, lowerv4 ops/agg/trans/value_list.rs): the side chain
//! of an abi `NumDyn` whose sum words stay 0 and whose count is the values', so it merges and spills as that state does. A
//! node holds its values behind it, `NumNode::len` their bytes.
use gravity_abi::breaker::{NumDyn, NumNode};
use types_error::{PgError, PgResult};

/// The values of a list's first node, then twice as many a node up to `NODE_MAX`.
const NODE_MIN: usize = 3;
const NODE_MAX: usize = 1 << 16;
const WORD: usize = 8;

/// A float8 as an integer that orders as PostgreSQL orders it: NaN last and all alike.
#[inline(always)]
fn key(bits: u64) -> i64 {
    let v = if f64::from_bits(bits).is_nan() { f64::NAN.to_bits() & (u64::MAX >> 1) } else { bits } as i64;
    flip(v)
}

/// `key`'s own inverse on what it gives.
#[inline(always)]
fn flip(v: i64) -> i64 {
    v ^ (((v >> 63) as u64) >> 1) as i64
}

/// The float8 of bits `v` appended to list `s`, a full node followed by a roomier one of `alloc`'s. `false`: it refused.
/// # Safety
/// The caller alone holds `s`, its nodes live and no other state's (a step after a merge writes to a source's).
#[inline(always)]
pub unsafe fn push(s: &mut NumDyn, v: u64, alloc: impl FnOnce(usize) -> *mut u8) -> bool {
    let mut node = s.side();
    let full = node.is_null() || !(*node).single() || (*node).len == (*node).cap;
    if full {
        node = grow(s, node, alloc);
        if node.is_null() {
            return false;
        }
    }
    node.add(1).cast::<u8>().add((*node).len as usize).cast::<i64>().write(key(v));
    (*node).len += WORD as u32;
    s.n = s.n.wrapping_add(1);
    true
}

/// A new first node of `s`, behind it those it had. # Safety: as `push`.
#[cold]
unsafe fn grow(s: &mut NumDyn, held: *mut NumNode, alloc: impl FnOnce(usize) -> *mut u8) -> *mut NumNode {
    let cap = if held.is_null() || !(*held).single() { NODE_MIN } else { (2 * (*held).cap as usize / WORD).min(NODE_MAX) } * WORD;
    let node = alloc(core::mem::size_of::<NumNode>() + cap).cast::<NumNode>();
    if node.is_null() {
        return node;
    }
    node.write(NumNode { next: held, len: 0, cap: cap as u32, raw: [0; 2] });
    match s.sides() + 1 {
        n if n < NumDyn::SIDES_MAX => s.set_side(node, n),
        // the chain is as long as a state can name: its own join wraps it
        _ => s.join(node, 1),
    }
    node
}

/// percentile_cont's value at fraction `p` of the values `v` (at least one), which it reorders.
fn cont(v: &mut [i64], p: f64) -> f64 {
    let last = (v.len() - 1) as f64;
    let (lo, hi) = ((p * last).floor(), (p * last).ceil());
    let part = narrow(v, lo as usize);
    let (v, past) = v.split_at_mut(part.end);
    let (_, &mut first, above) = v[part.start..].select_nth_unstable(lo as usize - part.start);
    let first = f64::from_bits(flip(first) as u64);
    if lo == hi {
        return first;
    }
    let second = f64::from_bits(flip(*above.iter().min().or(past.iter().min()).expect("a rank above")) as u64);
    lerp(p, last, lo, first, second)
}

/// Fewer values than this are ranked as they lie.
const FEW: usize = 48;

/// A part of `v`, which it reorders, that holds rank `k`: no value before it is larger than one in it, none behind it
/// smaller. All of `v` where the processor has no AVX-512.
fn narrow(v: &mut [i64], k: usize) -> core::ops::Range<usize> {
    #[cfg(target_arch = "x86_64")]
    if v.len() > FEW && std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("popcnt") {
        // SAFETY: the processor has both
        return unsafe { narrow_avx512(v, k) };
    }
    0..v.len()
}

/// `narrow` to `FEW` values or to values all alike, by pivots near the rank out of nine samples.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,popcnt")]
fn narrow_avx512(v: &mut [i64], k: usize) -> core::ops::Range<usize> {
    const SAMPLES: usize = 9;
    let (mut lo, mut hi) = (0, v.len());
    let mut spare = Vec::with_capacity(v.len() + 8); // alloc: Exec
    while hi - lo > FEW {
        let part = &mut v[lo..hi];
        let step = part.len() / SAMPLES;
        let mut s: [i64; SAMPLES] = core::array::from_fn(|i| part[step / 2 + i * step]);
        s.sort_unstable();
        let pivot = s[((k - lo) * SAMPLES / part.len()).clamp(1, SAMPLES - 2)];
        let mut below = split::<false>(part, pivot, &mut spare);
        if below == 0 {
            // the least value of the part: those like it go to the front
            below = split::<true>(part, pivot, &mut spare);
            if k < lo + below {
                return lo..lo + below;
            }
        }
        if k < lo + below { hi = lo + below } else { lo += below }
    }
    lo..hi
}

/// The values of `v` below `p` (with `ALIKE` those equal to it too) moved to its front, the others behind them: how many.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,popcnt")]
fn split<const ALIKE: bool>(v: &mut [i64], p: i64, spare: &mut Vec<i64>) -> usize {
    use core::arch::x86_64::*;
    assert!(spare.capacity() >= v.len() + 8);
    let pivot = _mm512_set1_epi64(p);
    let (mut front, mut rest) = (0, 0);
    for at in (0..v.len()).step_by(8) {
        let live: __mmask8 = if v.len() - at >= 8 { 0xff } else { (1 << (v.len() - at)) - 1 };
        // SAFETY: only the `live` words are read; `front <= at`, and the words written there are at most those read so far
        // (a whole vector's store ends by `at + 8`, the masked one after `front + its values`); `rest <= at` in `spare`
        unsafe {
            let x = _mm512_maskz_loadu_epi64(live, v.as_ptr().add(at));
            let low = if ALIKE { _mm512_mask_cmple_epi64_mask(live, x, pivot) } else { _mm512_mask_cmplt_epi64_mask(live, x, pivot) };
            let (packed, n) = (_mm512_maskz_compress_epi64(low, x), low.count_ones());
            if live == 0xff {
                _mm512_storeu_si512(v.as_mut_ptr().add(front).cast(), packed);
            } else {
                _mm512_mask_storeu_epi64(v.as_mut_ptr().add(front), ((1u32 << n) - 1) as __mmask8, packed);
            }
            _mm512_storeu_si512(spare.as_mut_ptr().add(rest).cast(), _mm512_maskz_compress_epi64(live & !low, x));
            front += n as usize;
            rest += (live & !low).count_ones() as usize;
        }
    }
    // SAFETY: `front + rest` is `v`'s length, and the loop wrote `rest` words of `spare`
    unsafe { core::ptr::copy_nonoverlapping(spare.as_ptr(), v.as_mut_ptr().add(front), rest) };
    front
}

/// percentile_cont at fraction `p` over list `s`; `None` when it is empty. A fraction out of range raises, as PostgreSQL's.
/// # Safety
/// The nodes of `s` are live and the caller's alone to reorder.
pub unsafe fn percentile_cont(s: &NumDyn, p: f64) -> PgResult<Option<f64>> {
    if !(0.0..=1.0).contains(&p) {
        let mut buf = [0u8; 40];
        let n = adt_float::io::format_g_message(p, 6, &mut buf);
        let p = core::str::from_utf8(&buf[..n]).expect("ascii");
        return Err(PgError::error(format!("percentile value {p} is not between 0 and 1")).with_sqlstate(types_error::ERRCODE_NUMERIC_VALUE_OUT_OF_RANGE).into()); // alloc: Cold
    }
    if s.n == 0 {
        return Ok(None);
    }
    let node = s.side();
    if s.sides() == 1 && (*node).single() && !(*node).shared() {
        return Ok(Some(cont(core::slice::from_raw_parts_mut(node.add(1).cast::<i64>(), (*node).len as usize / WORD), p)));
    }
    if s.n > NODE_MAX as u64 {
        return Ok(Some(cont_counted(s, p)));
    }
    let mut all = Vec::with_capacity(s.n as usize); // alloc: Exec
    each(s, |v| all.extend_from_slice(v));
    Ok(Some(cont(&mut all, p)))
}

/// `f` over the values of every node of `s`. # Safety: the nodes are live, nothing writes to them meanwhile.
unsafe fn each(s: &NumDyn, mut f: impl FnMut(&[i64])) {
    let Ok(()) = s.each_side(&mut |node: *mut NumNode| -> Result<(), core::convert::Infallible> {
        f(core::slice::from_raw_parts(node.add(1).cast::<i64>(), (*node).len as usize / WORD));
        Ok(())
    });
}

/// `cont` over a long list where it lies: the value of a rank by counting the values 16 bits at a time from the top, so
/// a group of any size takes one table of counts. # Safety: as `each`.
#[cold]
unsafe fn cont_counted(s: &NumDyn, p: f64) -> f64 {
    const SIGN: u64 = 1 << 63; // the values' order as unsigned words
    let last = (s.n - 1) as f64;
    let (lo, hi) = ((p * last).floor(), (p * last).ceil());
    let (mut rank, mut same, mut top) = (lo as u64, 0, 0u64); // `rank` among the values whose bits above `shift` are `top`
    let mut counts = vec![0u64; 1 << 16]; // alloc: Exec
    for shift in [48u32, 32, 16, 0] {
        counts.fill(0);
        let above = |w: u64| w.checked_shr(shift + 16).unwrap_or(0);
        each(s, |v| {
            for w in v.iter().map(|&x| x as u64 ^ SIGN).filter(|&w| above(w) == top) {
                counts[(w >> shift) as usize & 0xffff] += 1;
            }
        });
        let mut at = 0;
        while rank >= counts[at] {
            rank -= counts[at];
            at += 1;
        }
        (same, top) = (counts[at], top << 16 | at as u64);
    }
    let value = |w: u64| f64::from_bits(flip((w ^ SIGN) as i64) as u64);
    if lo == hi {
        return value(top);
    }
    let mut next = top;
    if rank + 1 == same {
        next = u64::MAX;
        each(s, |v| next = v.iter().map(|&x| x as u64 ^ SIGN).filter(|&w| w > top).fold(next, u64::min));
    }
    lerp(p, last, lo, value(top), value(next))
}

/// orderedsetaggs.c's proportion and float8_lerp, rounded as the platform's PostgreSQL rounds them.
fn lerp(p: f64, last: f64, lo: f64, first: f64, second: f64) -> f64 {
    fp_contract::fmadd(fp_contract::fnmsub(p, last, lo), second - first, first)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn node(need: usize) -> *mut u8 {
        Vec::leak(vec![0u64; need.div_ceil(8)]).as_mut_ptr().cast() // alloc: Cold
    }

    fn list(v: &[f64]) -> NumDyn {
        let mut s = NumDyn::default();
        // SAFETY: `s` and its nodes are this test's
        v.iter().for_each(|x| assert!(unsafe { push(&mut s, x.to_bits(), node) }));
        s
    }

    /// Any split of the values into lists merged in any order gives the percentile of the sorted values, twice over.
    #[test]
    fn a_merged_list_has_the_percentiles_of_its_values() {
        let mut seed = 0x2545_f491_4f6c_dd1du64;
        let mut next = |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        for round in 0..300 {
            let mut v: Vec<f64> = (0..1 + next(if round % 50 == 0 { 300_000 } else { 200 })).map(|_| next(1000) as f64 / 8.0 - 60.0).collect();
            let mut all = NumDyn::default();
            let mut at = 0;
            while at < v.len() {
                let to = v.len().min(at + 1 + next(v.len()));
                all.merge(&list(&v[at..to]));
                at = to;
            }
            assert_eq!(all.n as usize, v.len());
            v.sort_by(f64::total_cmp);
            for p in [0.0, 0.1, 0.5, 0.9, 0.99, 1.0] {
                let x = p * (v.len() - 1) as f64;
                let (lo, hi) = (v[x.floor() as usize], v[x.ceil() as usize]);
                // SAFETY: as above
                assert_eq!(unsafe { percentile_cont(&all, p) }.unwrap(), Some(lo + (x - x.floor()) * (hi - lo)), "round {round} at {p}");
            }
        }
    }

    /// NaN sorts last whatever its sign, the infinities at the ends; an empty list is NULL, a fraction out of range an error.
    #[test]
    fn the_edges_are_postgresqls() {
        let s = list(&[f64::NAN, 1.0, f64::NEG_INFINITY, -f64::NAN, -2.5, f64::INFINITY]);
        // SAFETY: as above
        let at = |s: &NumDyn, p| unsafe { percentile_cont(s, p) };
        assert_eq!([0.0, 0.2, 0.4, 0.6].map(|p| at(&s, p).unwrap().unwrap()), [f64::NEG_INFINITY, -2.5, 1.0, f64::INFINITY]);
        assert!(at(&s, 0.8).unwrap().unwrap().is_nan() && at(&s, 1.0).unwrap().unwrap().is_nan());
        assert_eq!(at(&NumDyn::default(), 0.5).unwrap(), None);
        for (p, text) in [(1.5, "1.5"), (-0.25, "-0.25"), (f64::NAN, "NaN")] {
            assert_eq!(at(&NumDyn::default(), p).unwrap_err().message(), format!("percentile value {text} is not between 0 and 1")); // alloc: Cold
        }
    }

    /// A list too long to copy is ranked where it lies: the same answers at every rank kind, repeats and NaN among them.
    #[test]
    fn a_long_list_is_ranked_in_place() {
        for spread in [3u64, 1 << 20, u64::MAX] {
            let mut seed = 0x9e37_79b9_7f4a_7c15u64;
            let mut v: Vec<f64> = (0..NODE_MAX + 4001).map(|i| {
                seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
                if i % 4099 == 0 { f64::NAN } else { ((seed >> 11) % spread) as f64 * if i % 3 == 0 { -1.5 } else { 0.25 } }
            }).collect();
            let s = list(&v);
            assert!(s.sides() > 1);
            for p in [0.0, 0.1, 0.333, 0.5, 0.75, 0.9, 0.98, 0.9999, 1.0] {
                // SAFETY: as above
                let (long, short) = (unsafe { cont_counted(&s, p) }, cont(&mut v.iter().map(|x| key(x.to_bits())).collect::<Vec<_>>(), p));
                assert_eq!(long.to_bits() & !SIGN_BIT, short.to_bits() & !SIGN_BIT, "{long} {short} at {p}");
                assert!(long.is_nan() || long == short);
            }
            v.clear();
        }
    }

    /// The part `narrow` leaves holds its rank, whatever the length, the repeats and the order: the values about it are
    /// those of the sorted list, and none is lost.
    #[test]
    fn a_narrowed_part_holds_its_rank() {
        let mut seed = 0x2545_f491_4f6c_dd1du64;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut narrowed = 0;
        for n in (1..300).chain([1000, 1003, 4096, 20_001]) {
            for spread in [1, 2, 5, 1000, u64::MAX] {
                let made: Vec<i64> = (0..n).map(|_| (next() % spread) as i64 - 2).collect();
                let mut sorted = made.clone();
                sorted.sort_unstable();
                let rising = sorted.clone();
                let falling = sorted.iter().rev().copied().collect::<Vec<_>>();
                for given in [made, rising, falling] {
                    for k in [0, n / 2, n * 9 / 10, n - 1, next() as usize % n] {
                        let mut v = given.clone();
                        let part = narrow(&mut v, k);
                        assert!(part.contains(&k));
                        narrowed += (part.len() < n) as usize;
                        let (low, high) = (v[part.clone()].iter().min().unwrap(), v[part.clone()].iter().max().unwrap());
                        assert!(v[..part.start].iter().all(|x| x <= low) && v[part.end..].iter().all(|x| x >= high), "{n} values, rank {k}");
                        v[part.clone()].sort_unstable();
                        assert_eq!(v[k], sorted[k], "{n} values, rank {k}");
                        v.sort_unstable();
                        assert_eq!(v, sorted, "{n} values, rank {k}");
                    }
                }
            }
        }
        #[cfg(target_arch = "x86_64")]
        assert_eq!(narrowed > 0, std::arch::is_x86_feature_detected!("avx512f"));
    }

    const SIGN_BIT: u64 = 1 << 63;
}
