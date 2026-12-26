//! The packed order of a run's rows: the bits in which the rows' `[flags, word]` pairs differ, over as many leading keys
//! as fit, laid beside the row's index in one 128-bit word, and the words ordered (an LSD radix or std's sort). One pass
//! decides every key it holds; rows that tie are packed again by the keys that follow, rows that tie on the word of a
//! text ordered by its bytes by the bytes that follow, and only rows that tie on another image's word are compared
//! (`RowCmp::cmp_from`). The order is the row compare's (`RowCmp::cmp`), and rows equal in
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
            None if image.is_some_and(|k| rc.bytes_key(k).is_some()) => pack_text(rc, base, rb, image.unwrap_or(0), 0, t, b, poll)?,
            None => compare(image.unwrap_or(keys), t, b, poll)?,
        }
    }
    Ok(())
}

/// The bytes of a text one `pack_text` pass orders, and the passes after which rows that still tie are compared.
const TEXT: usize = 11;
const TEXT_PASSES: usize = 4;

/// The rows of `a`, equal in the keys before the bytes-ordered text `k` and in its word (the first 8 bytes), in order: by
/// the next `TEXT` bytes and whether the text ends in them, then each group of ties by the bytes past those its rows share,
/// rows of one text by the keys that follow.
unsafe fn pack_text(rc: &RowCmp, base: *const u8, rb: usize, k: usize, pass: usize, a: &mut [u128], b: &mut [u128], poll: &mut Poll<'_>) -> Result<(), Stopped> {
    let row = |x: u128| base.add(x as u32 as usize * rb);
    let Some((at, desc)) = rc.bytes_key(k).filter(|_| a.len() > FEW && pass < TEXT_PASSES) else {
        return sort_by(poll, a, b, |&x, &y| rc.cmp_from(k, row(x), row(y)).then_with(|| (x as u32).cmp(&(y as u32))));
    };
    if *(row(a[0]) as *const u64).add(2 * k) != 1 {
        return pack_from(rc, base, rb, k + 1, a, b, poll); // NULLs
    }
    let text = |x: u128| rc.text(k, row(x).add(at));
    let mut from = 8;
    if pass > 0 {
        let first = text(a[0]);
        from = first.len();
        for (i, &x) in a.iter().enumerate().skip(1) {
            poll.batch(i)?;
            from = shared(&first[..from], text(x));
        }
    }
    // the end of a text before `from`, or how many of the bytes behind it (`TEXT` + 1: more than the word holds) are its own
    let more = 8 + TEXT as u128 + 1;
    for (i, x) in a.iter_mut().enumerate() {
        poll.batch(i)?;
        let s = text(*x);
        let mut w = [0u8; 16];
        let rest = s.get(from..).unwrap_or(&[]);
        let n = rest.len().min(TEXT);
        w[..n].copy_from_slice(&rest[..n]);
        let ends = (s.len() + 8).saturating_sub(from).min(more as usize) as u128;
        let w = u128::from_be_bytes(w) | ends << INDEX;
        *x = if desc { !w & u128::MAX << INDEX } else { w } | *x as u32 as u128;
    }
    order_words(a, b, KEY, poll)?;
    for t in a.chunk_by_mut(|x, y| x >> INDEX == y >> INDEX).filter(|t| t.len() > 1) {
        let b = &mut b[..spare(t.len())];
        let ends = (if desc { !t[0] } else { t[0] }) >> INDEX & 0xff;
        if ends == more {
            pack_text(rc, base, rb, k, pass + 1, t, b, poll)?;
        } else {
            pack_from(rc, base, rb, k + 1, t, b, poll)?;
        }
    }
    Ok(())
}

/// How many leading bytes `x` and `y` share.
fn shared(x: &[u8], y: &[u8]) -> usize {
    let whole = x.chunks_exact(8).zip(y.chunks_exact(8)).take_while(|(a, b)| a == b).count() * 8;
    whole + x[whole..].iter().zip(&y[whole..]).take_while(|(a, b)| a == b).count()
}

/// From this many words on a radix digit takes 11 bits, below it 8 (its counts cost more than the pass it saves).
const WIDE_ROWS: usize = 1 << 14;

/// A group of words equal in their leading digits is put right by insertion up to this many, sorted anew past it.
const GROUP: usize = 20;

/// `a`'s words ascending, `bits` key bits above their indexes: as they stand (rows that came ordered); by their two leading
/// digits where those tell most of them apart (`spread`), each group that ties in them by what is below; by an LSD radix
/// where its passes are fewer than half the compares' depth; else by std's sort (polled past `SORT_RUN` words).
fn order_words(a: &mut [u128], b: &mut [u128], bits: u32, poll: &mut Poll<'_>) -> Result<(), Stopped> {
    if a.is_sorted() {
        return Ok(());
    }
    let digit = if a.len() < WIDE_ROWS { 8 } else { 11 };
    if a.len() >= RADIX_ROWS && bits > 3 * digit && spread(a, INDEX + bits - 2 * digit) {
        let lo = bits - 2 * digit;
        radix_by(digit, a, b, lo, bits, poll)?;
        for t in a.chunk_by_mut(|x, y| x >> (INDEX + lo) == y >> (INDEX + lo)).filter(|t| t.len() > 1) {
            if t.len() <= GROUP {
                insertion(t);
            } else {
                order_words(t, &mut b[..spare(t.len())], lo, poll)?;
            }
        }
        return Ok(());
    }
    if a.len() < RADIX_ROWS || 2 * bits.div_ceil(digit) > a.len().ilog2() {
        return sort_by(poll, a, b, |x, y| x.cmp(y));
    }
    radix_by(digit, a, b, 0, bits, poll)
}

/// Whether the words' bits from `from` on tell them apart: of 256 words at even distances at most 4 share them with
/// another, so the groups that do are small (words of 8,000 values or fewer would show 4 pairs).
fn spread(a: &[u128], from: u32) -> bool {
    let mut w = [0u32; RADIX_ROWS];
    let step = a.len() / w.len();
    w.iter_mut().zip(a.iter().step_by(step)).for_each(|(w, x)| *w = (x >> from) as u32);
    w.sort_unstable();
    w.windows(2).filter(|w| w[0] == w[1]).count() <= 4
}

fn insertion(t: &mut [u128]) {
    for i in 1..t.len() {
        let (x, mut j) = (t[i], i);
        while j > 0 && t[j - 1] > x {
            t[j] = t[j - 1];
            j -= 1;
        }
        t[j] = x;
    }
}

fn radix_by(digit: u32, a: &mut [u128], b: &mut [u128], lo: u32, hi: u32, poll: &mut Poll<'_>) -> Result<(), Stopped> {
    if digit == 8 { radix::<8, 256>(a, b, lo, hi, poll) } else { radix::<11, 2048>(a, b, lo, hi, poll) }
}

/// The digits' counts of one pass over the words, then a pass a digit from the lowest on, `D` bits (`N` values) each: the
/// words in the order of key bits `lo..hi`, equal ones as they came.
fn radix<const D: u32, const N: usize>(a: &mut [u128], b: &mut [u128], lo: u32, hi: u32, poll: &mut Poll<'_>) -> Result<(), Stopped> {
    const PASSES: usize = KEY.div_ceil(8) as usize;
    let passes = (hi - lo).div_ceil(D) as usize;
    let mut at = [[0u32; N]; PASSES];
    let digit = |x: u128, p: usize| (x >> (INDEX + lo + p as u32 * D)) as usize & (N - 1);
    for part in a.chunks(SORT_RUN) {
        poll.tick()?;
        for &x in part {
            at[..passes].iter_mut().enumerate().for_each(|(p, n)| n[digit(x, p)] += 1);
        }
    }
    let (mut from, mut to) = (&mut *a, &mut *b);
    for (p, at) in at[..passes].iter_mut().enumerate() {
        let mut next = 0;
        at.iter_mut().for_each(|n| next += core::mem::replace(n, next));
        for part in from.chunks(SORT_RUN) {
            poll.tick()?;
            for &x in part {
                let n = &mut at[digit(x, p)];
                to[*n as usize] = x;
                *n += 1;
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
            let mut got = vec![0u32; n]; // alloc: Cold
            assert!(unsafe { order_span(&rc, base, rb, &mut got) });
            let mut want: Vec<u32> = (0..n as u32).collect();
            want.sort_by(|&x, &y| unsafe { rc.cmp(base.add(x as usize * rb), base.add(y as usize * rb)) });
            assert!(got == want, "round {round}, {n} rows");
        }
    }

    /// A text key ordered by its bytes and a word behind it, the texts of a few letters (a zero byte among them) behind
    /// shared beginnings of many lengths, some NULL: the packed order is the row compare's.
    #[test]
    fn texts_that_tie_on_their_first_bytes_order_by_the_rest() {
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let mut rnd = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            (s >> 7) % n
        };
        const WORDS: usize = 5;
        for (round, n) in [2usize, 5, 40, 255, 300, 5000, 40_000].into_iter().cycle().take(42).enumerate() {
            let desc = round % 2 == 1;
            let rc = RowCmp::fixed(2, SortSpec::pack(&[(Some((32, 127)), desc), (None, false)]).unwrap());
            let heads: [Vec<u8>; 4] = [Vec::new(), b"toolu_01".to_vec(), b"toolu_01-and-a-long-beginning-all-share".to_vec(), vec![b'x'; 3 + rnd(60) as usize]]; // alloc: Cold
            let texts: Vec<Option<Vec<u8>>> = (0..n)
                .map(|_| {
                    let mut t = heads[rnd(4) as usize].clone();
                    t.truncate(if rnd(4) == 0 { rnd(12) as usize } else { usize::MAX });
                    t.extend((0..rnd([3, 30][round / 7 % 2])).map(|_| b"\0ab"[rnd(3) as usize]));
                    (rnd(20) != 0).then_some(t)
                })
                .collect();
            let mut rows = vec![0u64; n * WORDS]; // alloc: Cold
            for (i, t) in texts.iter().enumerate() {
                let (at, r) = (rows.len(), WORDS * i);
                let Some(t) = t else {
                    (rows[r], rows[r + 2], rows[r + 3]) = (2, 1, rnd(3));
                    continue;
                };
                let mut image = vec![0u8; 4]; // alloc: Cold
                image.extend(t);
                let mut word = [0u8; 8];
                word[..t.len().min(8)].copy_from_slice(&t[..t.len().min(8)]);
                let word = u64::from_be_bytes(word);
                (rows[r], rows[r + 1], rows[r + 2], rows[r + 3]) = (1, if desc { !word } else { word }, 1, rnd(3));
                rows[r + 4] = image.len() as u64 | ((at - r - 4) as u64 * 8) << 32;
                image.resize(image.len().next_multiple_of(8), 0);
                rows.extend(image.chunks(8).map(|c| u64::from_ne_bytes(c.try_into().unwrap())));
            }
            let (base, rb) = (rows.as_ptr() as *const u8, 8 * WORDS);
            let mut got = vec![0u32; n]; // alloc: Cold
            assert!(unsafe { order_span(&rc, base, rb, &mut got) });
            let mut want: Vec<u32> = (0..n as u32).collect();
            want.sort_by(|&x, &y| {
                let (a, b) = (&texts[x as usize], &texts[y as usize]);
                let by_text = match (a, b) {
                    (Some(a), Some(b)) => if desc { b.cmp(a) } else { a.cmp(b) },
                    _ => a.is_none().cmp(&b.is_none()),
                };
                by_text.then(rows[WORDS * x as usize + 3].cmp(&rows[WORDS * y as usize + 3]))
            });
            assert!(got == want, "round {round}, {n} rows");
            want.sort();
            want.sort_by(|&x, &y| unsafe { rc.cmp(base.add(x as usize * rb), base.add(y as usize * rb)) });
            assert!(got == want, "round {round}, {n} rows: the row compare");
        }
    }

    /// A hashed text key (`KFLAG_HASHED`) and a word behind it: texts whose words collide, one another's beginning or of the
    /// same length among them, part by their bytes, equal ones come together ordered by the next key.
    #[test]
    fn hashed_texts_of_one_word_part_by_their_bytes() {
        use crate::host_abi::{KFLAG_HASHED, VAR_TBL, VAR_WIDTH};
        let texts: [&[u8]; 7] = [b"", b"a", b"b", b"ab\0", b"ab", b"a longer text than eight", b"a longer text than nine"];
        for desc in [false, true] {
            let spec = SortSpec::pack(&[(Some((32, VAR_WIDTH)), desc), (None, false)]).unwrap().0;
            let tbl = [40, 4, 1 | VAR_TBL, 0, spec as u32, (spec >> 32) as u32, 1, 0, 0, 32, 0, KFLAG_HASHED, 0, 0];
            let rc = unsafe { RowCmp::of(tbl.as_ptr()) };
            for n in [3usize, 60, 3000] {
                let mut rows = vec![0u64; 5 * n]; // alloc: Cold
                for i in 0..n {
                    let (t, at) = (texts[i * 5 % 7], rows.len());
                    let word = (i * 5 % 7 % 3) as u64;
                    rows[5 * i..5 * i + 5].copy_from_slice(&[1, if desc { !word } else { word }, 1, (n - i) as u64, (t.len() + 4) as u64 | ((at - 5 * i - 4) as u64 * 8) << 32]);
                    let mut image = [&[0u8; 4][..], t].concat();
                    image.resize(image.len().next_multiple_of(8), 0);
                    rows.extend(image.chunks(8).map(|c| u64::from_ne_bytes(c.try_into().unwrap())));
                }
                let mut got = vec![0u32; n]; // alloc: Cold
                assert!(unsafe { order_span(&rc, rows.as_ptr() as *const u8, 40, &mut got) });
                let key = |i: u32| (i as usize * 5 % 7 % 3, texts[i as usize * 5 % 7]);
                let mut want: Vec<u32> = (0..n as u32).collect();
                want.sort_by(|&x, &y| if desc { key(y).cmp(&key(x)) } else { key(x).cmp(&key(y)) }.then(y.cmp(&x)));
                assert!(got == want, "{n} rows, desc {desc}: {got:?}");
            }
        }
    }

    /// Words by their leading digits, the ties behind: random ones, few values in front of random bits, values that share
    /// their leading digits in groups of every size, and one far value that hides groups the sample cannot see.
    #[test]
    fn words_order_by_their_leading_digits_first() {
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let mut rnd = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let never = || false;
        for n in [256usize, 300, 5000, 16_384, 60_000] {
            for (kind, bits) in [(0, 64u32), (1, 96), (2, 60), (3, 60), (4, 37), (5, 64)] {
                let mut a: Vec<u128> = (0..n)
                    .map(|i| {
                        let r = rnd() as u128;
                        let key = match kind {
                            0 => r,
                            1 => r << 32 | (rnd() >> 32) as u128,
                            2 => (r % 7) << 50 | (rnd() >> 14) as u128,
                            3 => (r % (n as u128 / 30 + 1)).wrapping_mul(0x1f_3a5b_7c91) % (1 << 40) << 20 | (rnd() % 5) as u128,
                            4 => (r % 60_000) << 20 | (rnd() % 3000) as u128,
                            _ => if i % 50 == 1 { 7 << 60 | (rnd() >> 8) as u128 } else { r },
                        };
                        (key & (u128::MAX >> (128 - bits))) << INDEX | i as u128
                    })
                    .collect();
                let (mut want, mut b) = (a.clone(), vec![0u128; spare(n)]); // alloc: Cold
                want.sort();
                assert_eq!(order_words(&mut a, &mut b, bits, &mut Poll::new(&never)), Ok(()));
                assert!(a == want, "{n} words of kind {kind}");
            }
        }
    }

    /// A pending abort stops the order.
    #[test]
    fn a_pending_abort_stops_the_packed_order() {
        let rows: Vec<[u64; 2]> = (0..10_000u64).map(|i| [1, i.wrapping_mul(0x9e37_79b9) % 977]).collect();
        let rc = RowCmp::fixed(1, SortSpec(0));
        let (yes, mut a, mut b) = (|| true, (0..rows.len()).map(unordered).collect::<Vec<_>>(), vec![0u128; rows.len()]); // alloc: Cold
        assert_eq!(unsafe { pack_order(&rc, rows.as_ptr() as *const u8, 16, &mut a, &mut b, &mut Poll::new(&yes)) }, Err(Stopped));
    }
}
