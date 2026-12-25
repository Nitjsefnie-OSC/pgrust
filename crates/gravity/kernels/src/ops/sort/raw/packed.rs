//! The packed order of a run's rows: the bits in which the rows' `[flags, word]` pairs differ, over as many leading keys
//! as fit, laid beside the row's index in one 128-bit word, and the words ordered (an LSD radix or std's sort). One pass
//! decides every key it holds; rows that tie are packed again by the keys that follow, and only rows that tie on an
//! image's word are compared (`RowCmp::cmp_from`). The order is the row compare's (`RowCmp::cmp`), and rows equal in
//! every packed key keep their arrival order.
use crate::ops::sort::polled::{sort_by, Poll, Stopped, SORT_RUN};
use crate::ops::sort::rowsort::ROWCMP_KEYS;
use crate::host_abi::RowCmp;

/// The bits a row's index takes at the low end of its word, and the key bits left above them (a key's pair takes 66 at most).
const INDEX: u32 = 32;
const KEY: u32 = 128 - INDEX;
/// From this many rows on a radix may order the words, through a second array; and a group of so few rows is compared outright.
pub(crate) const RADIX_ROWS: usize = 256;
const FEW: usize = 4;

/// Key bits `lo..lo + bits` of row word `at` (`2k` key `k`'s flags, `2k + 1` its word).
#[derive(Clone, Copy, Default)]
struct Take {
    at: usize,
    lo: u32,
    bits: u32,
}

/// Row `i`'s word before any order: its index alone.
pub(crate) fn unordered(i: usize) -> u128 {
    i as u128
}

/// The spare words `pack_order` needs beside `n` words.
pub(crate) fn spare(n: usize) -> usize {
    if n < RADIX_ROWS { 0 } else { n }
}

/// `a` (each word a row's index, ascending) in the order of `rc` over the rows of `rb` bytes at `base`; the index stays
/// the low half of each word. `b`: `spare(a.len())` words. `Err`: `a` holds its rows in no order.
/// # Safety
/// The indexes name live run rows of `rc`'s table, whose order is `Order::Images`.
pub(crate) unsafe fn pack_order(rc: &RowCmp, base: *const u8, rb: usize, a: &mut [u128], b: &mut [u128], poll: &mut Poll<'_>) -> Result<(), Stopped> {
    pack_from(rc, base, rb, 0, a, b, poll)
}

unsafe fn pack_from(rc: &RowCmp, base: *const u8, rb: usize, k0: usize, a: &mut [u128], b: &mut [u128], poll: &mut Poll<'_>) -> Result<(), Stopped> {
    let row = |x: u128| base.add(x as u32 as usize * rb);
    let compare = |k: usize, a: &mut [u128], b: &mut [u128], poll: &mut Poll<'_>| {
        sort_by(poll, a, b, |&x, &y| rc.cmp_from(k, row(x), row(y)).then_with(|| (x as u32).cmp(&(y as u32))))
    };
    let keys = rc.keys().min(ROWCMP_KEYS);
    if a.len() <= FEW || k0 >= keys {
        return if a.len() < 2 || k0 >= rc.keys() { Ok(()) } else { compare(k0, a, b, poll) };
    }
    // the keys up to the first with an image: the row words whose bits differ among these rows
    let image = (k0..keys).find(|&k| rc.has_image(k));
    let (from, words) = (2 * k0, 2 * (image.map_or(keys, |k| k + 1) - k0));
    let (mut and, mut or) = ([u64::MAX; 2 * ROWCMP_KEYS], [0u64; 2 * ROWCMP_KEYS]);
    for (i, &x) in a.iter().enumerate() {
        poll.batch(i)?;
        let r = (row(x) as *const u64).add(from);
        for (j, (n, o)) in and.iter_mut().zip(or.iter_mut()).enumerate().take(words) {
            let w = r.add(j).read_unaligned();
            (*n, *o) = (*n & w, *o | w);
        }
    }
    let (mut takes, mut n, mut bits, mut next) = ([Take::default(); 2 * ROWCMP_KEYS], 0, 0, None);
    for j in 0..words {
        let v = and[j] ^ or[j];
        if v == 0 {
            continue;
        }
        let t = Take { at: from + j, lo: v.trailing_zeros(), bits: 64 - v.leading_zeros() - v.trailing_zeros() };
        if bits + t.bits > KEY {
            next = Some(k0 + j / 2);
            break;
        }
        (takes[n], n, bits) = (t, n + 1, bits + t.bits);
    }
    if n != 0 {
        for (i, x) in a.iter_mut().enumerate() {
            poll.batch(i)?;
            let (index, r) = (*x as u32, row(*x) as *const u64);
            let mut w = 0u128;
            for t in &takes[..n] {
                w = w << t.bits | (r.add(t.at).read_unaligned() >> t.lo & (u64::MAX >> (64 - t.bits))) as u128;
            }
            *x = w << INDEX | index as u128;
        }
        order_words(a, b, bits, poll)?;
    }
    if next.is_none() && image.is_none() && keys == rc.keys() {
        return Ok(());
    }
    // what follows orders each group of ties: the keys that found no room, else the image and the keys behind it, or the
    // keys past `ROWCMP_KEYS`
    for t in a.chunk_by_mut(|x, y| x >> INDEX == y >> INDEX).filter(|t| t.len() > 1) {
        let b = &mut b[..spare(t.len())];
        match next {
            Some(k) => pack_from(rc, base, rb, k, t, b, poll)?,
            None => compare(image.unwrap_or(keys), t, b, poll)?,
        }
    }
    Ok(())
}

/// `a`'s words ascending, `bits` key bits above their indexes: by an LSD radix where its passes are fewer than half the
/// compares' depth, else by std's sort (polled past `SORT_RUN` words).
fn order_words(a: &mut [u128], b: &mut [u128], bits: u32, poll: &mut Poll<'_>) -> Result<(), Stopped> {
    let passes = bits.div_ceil(8);
    if a.len() < RADIX_ROWS || 2 * passes > a.len().ilog2() {
        return sort_by(poll, a, b, |x, y| x.cmp(y));
    }
    let (mut from, mut to) = (&mut *a, &mut *b);
    for p in 0..passes {
        let digit = |x: u128| x.to_le_bytes()[(INDEX / 8 + p) as usize] as usize;
        let mut at = [0usize; 257];
        for part in from.chunks(SORT_RUN) {
            poll.tick()?;
            part.iter().for_each(|&x| at[digit(x) + 1] += 1);
        }
        (0..256).for_each(|d| at[d + 1] += at[d]);
        for part in from.chunks(SORT_RUN) {
            poll.tick()?;
            for &x in part {
                let d = digit(x);
                (to[at[d]], at[d]) = (x, at[d] + 1);
            }
        }
        core::mem::swap(&mut from, &mut to);
    }
    if passes % 2 == 1 {
        to.copy_from_slice(from);
    }
    Ok(())
}

/// Whether key 0's words differ among rows that hold a value: packing decides something before key 0's image is read.
/// # Safety
/// `base` holds `n` live run rows of `rb` bytes.
pub(crate) unsafe fn leads(base: *const u8, rb: usize, n: usize) -> bool {
    let mut held = (0..n).map(|i| (base.add(i * rb) as *const [u64; 2]).read_unaligned()).filter(|k| k[0] == 1).map(|k| k[1]);
    held.next().is_some_and(|w| held.any(|x| x != w))
}

/// Rows `0..idx.len()` at `base` (`rb` bytes each) in `rc`'s order (`Order::Images`; any other: `RowCmp::total` false, the
/// caller's own sort), their indexes written to `idx`: a group sorted where it lies (lowerv4's incremental sort), no poll.
/// `false`: `idx` is left as it was.
/// # Safety
/// `base` holds the rows; `rc` is their table's.
pub unsafe fn order_span(rc: &RowCmp, base: *const u8, rb: usize, idx: &mut [u32]) -> bool {
    if !rc.total() || idx.len() > u32::MAX as usize {
        return false;
    }
    let never = || false;
    let (n, mut poll) = (idx.len(), Poll::new(&never));
    let mut few = [0u128; RADIX_ROWS];
    let (mut many, mut b) = (Vec::new(), vec![0u128; spare(n)]); // alloc: Exec
    let a = if n <= RADIX_ROWS {
        &mut few[..n]
    } else {
        many.resize(n, 0); // alloc: Exec
        &mut many[..]
    };
    a.iter_mut().enumerate().for_each(|(i, x)| *x = unordered(i));
    let done = pack_order(rc, base, rb, a, &mut b, &mut poll).is_ok();
    idx.iter_mut().zip(a.iter()).for_each(|(i, x)| *i = *x as u32);
    done
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ops::sort::rowsort::SortSpec;

    /// Rows of five keys (key 2 with a 4-byte image, once ascending and once descending) whose words differ in few bits,
    /// in all 64, or only through NULLs: the packed order is the row compare's with the arrival order last, at every size's
    /// road (compared outright, on the stack, by std's sort, by the radix, packed again past 96 bits).
    #[test]
    fn the_packed_order_is_the_row_compares() {
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let mut rnd = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        const WORDS: usize = 11;
        for (round, n) in [2usize, 4, 5, 17, 255, 256, 300, 4000, 70_000].into_iter().cycle().take(54).enumerate() {
            let desc = round % 2 == 1;
            let rc = RowCmp::fixed(5, SortSpec::pack(&[(None, false), (None, false), (Some((80, 4)), desc), (None, false)]).unwrap());
            // each key's distinct words and their spread: a narrow run of values, high bits alone, or whole words
            let kinds: Vec<(u64, u32)> = (0..5).map(|_| (1 + rnd() % 40, [0, 40, 57][(rnd() % 3) as usize])).collect();
            let wide = round % 3 == 0;
            let rows: Vec<u64> = (0..n)
                .flat_map(|_| {
                    let mut r = [0u64; WORDS];
                    for k in 0..5 {
                        let null = rnd() % 11 == 0;
                        let w = rnd() % kinds[k].0;
                        (r[2 * k], r[2 * k + 1]) = if null { (2, 0) } else { (1, if wide { w.wrapping_mul(0x9e37_79b9_7f4a_7c15) } else { w << kinds[k].1 }) };
                    }
                    r[10] = rnd() % 3;
                    r
                })
                .collect();
            let (base, rb) = (rows.as_ptr() as *const u8, 8 * WORDS);
            let mut got = vec![0u32; n];
            assert!(unsafe { order_span(&rc, base, rb, &mut got) });
            let mut want: Vec<u32> = (0..n as u32).collect();
            want.sort_by(|&x, &y| unsafe { rc.cmp(base.add(x as usize * rb), base.add(y as usize * rb)) });
            assert!(got == want, "round {round}, {n} rows");
        }
    }

    /// A pending abort stops the order.
    #[test]
    fn a_pending_abort_stops_the_packed_order() {
        let rows: Vec<[u64; 2]> = (0..10_000u64).map(|i| [1, i.wrapping_mul(0x9e37_79b9) % 977]).collect();
        let rc = RowCmp::fixed(1, SortSpec(0));
        let (yes, mut a, mut b) = (|| true, (0..rows.len()).map(unordered).collect::<Vec<_>>(), vec![0u128; rows.len()]);
        assert_eq!(unsafe { pack_order(&rc, rows.as_ptr() as *const u8, 16, &mut a, &mut b, &mut Poll::new(&yes)) }, Err(Stopped));
    }
}
