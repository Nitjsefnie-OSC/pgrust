//! The sort of a column's sample in compute_scalar_stats (analyze.c:2513): by value, equal values by sample position, with
//! compare_scalars' tupnoLink left behind it: an item whose link points at itself ends its group of equal values.

use core::cmp::Ordering;

use ::datum::Datum;
use ::mcx::{Mcx, PgVec};
use ::tuplesort::{apply_cmp, SortComparator};
use ::types_error::PgResult;

/// A value and its sample position.
pub(crate) type Item = (Datum, i32);

/// C's qsort_interruptible over compare_scalars, NOT std's sort: a user's btree comparator may be intransitive (contrib
/// cube's over mixed dimensions is), where C gives an arbitrary but safe order and std panics; the links are set as the
/// comparisons meet, as C sets them. An error of `cmp` ends the sort and comes back, `values` a permutation of its input.
pub(crate) fn sort_by_cmp(
    values: &mut [Item],
    link: &mut [i32],
    mut cmp: impl FnMut(Datum, Datum) -> PgResult<Ordering>,
    interrupts: fn() -> PgResult<()>,
) -> PgResult<()> {
    ::pg_qsort::pg_qsort_arg_interruptible(
        values,
        |a, b| -> PgResult<i32> {
            Ok(match cmp(a.0, b.0)? {
                Ordering::Less => -1,
                Ordering::Greater => 1,
                Ordering::Equal => {
                    let (lo, hi) = (a.1.min(b.1), a.1.max(b.1));
                    if link[lo as usize] < hi {
                        link[lo as usize] = hi;
                    }
                    if a.1 < b.1 { -1 } else { 1 }
                }
            })
        },
        interrupts,
    )
}

/// The same result for a comparator whose order is total and reached more cheaply than a comparison at a time: a type of
/// one word sorts by a word of the same order (`sort_words`), a numeric by its abbreviated key first, and a text column sorts by its bytes first, which brings equal values
/// together, so the locale compares each distinct value only. `false`: not such a comparator, nothing done. `values[i]` is
/// at sample position `i`, a text or a numeric uncompressed under its four-byte header.
pub(crate) fn sort_total(
    mcx: Mcx<'_>,
    cmp: SortComparator,
    values: &mut [Item],
    link: &mut [i32],
    interrupts: fn() -> PgResult<()>,
) -> PgResult<bool> {
    let n = values.len();
    let mut sorted: PgVec<'_, Item> = mcx::vec_with_capacity_in(mcx, n)?;
    // the second value of each neighbouring pair that is equal to the first links the first to it
    let mut push = |v: Item, equal: bool| {
        if let (true, Some(last)) = (equal, sorted.last()) {
            link[last.1 as usize] = v.1;
        }
        sorted.push(v);
    };
    if let Some(word) = order_word(cmp) {
        let mut words: PgVec<'_, (u64, i32)> = mcx::vec_with_capacity_in(mcx, n)?;
        words.extend(values.iter().map(|v| (word(v.0), v.1)));
        sort_words(mcx, &mut words)?;
        for (i, w) in words.iter().enumerate() {
            push(values[w.1 as usize], i > 0 && words[i - 1].0 == w.0);
        }
    } else if matches!(cmp, SortComparator::Numeric) {
        let image = |pos: i32| text_bytes(values[pos as usize].0);
        // the same image is the same value: most equal ones
        let full = |a: i32, b: i32| if image(a) == image(b) { Ordering::Equal } else { ::adt_numeric::sortsupport::numeric_fast_cmp(image(a), image(b)).cmp(&0) };
        let mut words: PgVec<'_, (u64, i32)> = mcx::vec_with_capacity_in(mcx, n)?;
        // an abbreviated key's signed order is the values' reversed
        words.extend(values.iter().map(|v| (!::adt_numeric::sortsupport::abbrev_word(text_bytes(v.0)) ^ 1 << 63, v.1)));
        sort_words(mcx, &mut words)?;
        sort_ties(&mut words, full);
        for (i, w) in words.iter().enumerate() {
            push(values[w.1 as usize], i > 0 && words[i - 1].0 == w.0 && full(words[i - 1].1, w.1).is_eq());
        }
    } else if matches!(cmp, SortComparator::TextC) || matches!(cmp, SortComparator::TextLocale(l) if l.deterministic) {
        let bytes = |pos: i32| text_bytes(values[pos as usize].0);
        let mut order: PgVec<'_, (u64, i32)> = mcx::vec_with_capacity_in(mcx, n)?;
        order.extend(values.iter().map(|v| (prefix(text_bytes(v.0)), v.1)));
        sort_words(mcx, &mut order)?;
        sort_ties(&mut order, |a, b| bytes(a).cmp(bytes(b)));
        interrupts()?;
        // each distinct value with its places in `order`
        let mut runs: PgVec<'_, (Datum, u32, u32)> = PgVec::new_in(mcx);
        for (i, o) in order.iter().enumerate() {
            match runs.last_mut() {
                Some(r) if order[r.1 as usize].0 == o.0 && text_bytes(r.0) == bytes(o.1) => r.2 += 1,
                _ => {
                    mcx::pgvec_reserve(&mut runs, 1)?;
                    runs.push((values[o.1 as usize].0, i as u32, 1));
                }
            }
        }
        if let SortComparator::TextLocale(l) = cmp {
            if !sort_by_weights(mcx, l, &mut runs, interrupts)? {
                ::pg_qsort::pg_qsort_arg_interruptible(&mut runs, |a, b| Ok(apply_cmp(cmp, a.0, b.0)), interrupts)?;
            }
        }
        for r in runs.iter() {
            for (i, o) in order[r.1 as usize..(r.1 + r.2) as usize].iter().enumerate() {
                push(values[o.1 as usize], i > 0);
            }
        }
    } else {
        return Ok(false);
    }
    values.copy_from_slice(&sorted);
    Ok(true)
}

/// Fewer words than this are sorted by comparisons: a radix's counts cost more than they save.
const RADIX_ROWS: usize = 1 << 11;

/// Words beside their sample positions, which ascend, sorted by word, equal words by position: a radix from the lowest
/// digit on over the bits the words differ in, which keeps equal words as they came. A column of few values, or of small
/// ones, takes a pass or two.
fn sort_words(mcx: Mcx<'_>, words: &mut [(u64, i32)]) -> PgResult<()> {
    const DIGIT: u32 = 11;
    const PASSES: usize = u64::BITS.div_ceil(DIGIT) as usize;
    if words.is_sorted_by_key(|w| w.0) {
        return Ok(());
    }
    if words.len() < RADIX_ROWS {
        words.sort_unstable();
        return Ok(());
    }
    let (lo, hi) = words.iter().fold((u64::MAX, 0), |(lo, hi), w| (lo.min(w.0), hi.max(w.0)));
    let passes = (u64::BITS - (hi - lo).leading_zeros()).div_ceil(DIGIT) as usize;
    let digit = |w: u64, p: usize| ((w - lo) >> (p as u32 * DIGIT)) as usize & ((1 << DIGIT) - 1);
    let mut at = [[0u32; 1 << DIGIT]; PASSES];
    for w in words.iter() {
        at[..passes].iter_mut().enumerate().for_each(|(p, n)| n[digit(w.0, p)] += 1);
    }
    let mut spare: PgVec<'_, (u64, i32)> = mcx::vec_with_capacity_in(mcx, words.len())?;
    spare.extend_from_slice(words);
    let (mut from, mut to) = (&mut *words, &mut spare[..]);
    for (p, at) in at[..passes].iter_mut().enumerate() {
        let mut next = 0;
        at.iter_mut().for_each(|n| next += core::mem::replace(n, next));
        for &w in from.iter() {
            let n = &mut at[digit(w.0, p)];
            to[*n as usize] = w;
            *n += 1;
        }
        core::mem::swap(&mut from, &mut to);
    }
    if passes % 2 == 1 {
        to.copy_from_slice(from);
    }
    Ok(())
}

/// `sort_words`' order with equal words by `cmp` of their positions' values, then by position.
fn sort_ties(words: &mut [(u64, i32)], cmp: impl Fn(i32, i32) -> Ordering) {
    for t in words.chunk_by_mut(|a, b| a.0 == b.0).filter(|t| t.len() > 1) {
        t.sort_unstable_by(|a, b| cmp(a.1, b.1).then(a.1.cmp(&b.1)));
    }
}

/// Bytes of first-level weights `sort_by_weights` keeps at most.
const WEIGHTS_MAX: usize = 16 << 20;

/// Distinct texts sorted by the first level of their sort images (strxfrm, up to its first separator), ties by the
/// locale's comparison: a tenth of a strcoll a comparison. An ASCII text's weights are its characters', looked up; that
/// and the image itself are guesses at the order (contractions; `PgLocale::pg_strxfrm_enabled`), so each pair of
/// neighbours is then compared by the locale: all in order is the sorted order. `false`: a pair is not, or the weights
/// pass `WEIGHTS_MAX`; the order of `runs` is then arbitrary.
fn sort_by_weights(
    mcx: Mcx<'_>,
    locale: &'static ::pg_locale::PgLocale,
    runs: &mut [(Datum, u32, u32)],
    interrupts: fn() -> PgResult<()>,
) -> PgResult<bool> {
    const SEPARATOR: u8 = 1;
    /// The most weight bytes a character's table entry has.
    const CHAR: usize = 7;
    // the table takes some 64 comparisons' time
    if runs.len() < 64 {
        return Ok(false);
    }
    let mut image: PgVec<'_, u8> = PgVec::new_in(mcx);
    let mut first_level = |text: &[u8], out: &mut PgVec<'_, u8>| -> PgResult<usize> {
        let mut room = (8 * text.len() + 16).max(image.len());
        loop {
            mcx::pgvec_reserve(&mut image, room)?;
            image.resize(room, 0);
            let len = locale.pg_strnxfrm(&mut image, text)?;
            if len < room {
                let n = image[..len].iter().position(|&b| b == SEPARATOR).unwrap_or(len);
                mcx::pgvec_reserve(out, n)?;
                out.extend_from_slice(&image[..n]);
                return Ok(n);
            }
            room = len + 1;
        }
    };
    // a character's weight bytes, their number last
    let mut chars = [[0u8; CHAR + 1]; 128];
    let mut one: PgVec<'_, u8> = PgVec::new_in(mcx);
    for (c, w) in chars.iter_mut().enumerate().skip(1) {
        one.clear();
        let n = first_level(&[c as u8], &mut one)?;
        if n > CHAR {
            return Ok(false);
        }
        w[..n].copy_from_slice(&one);
        w[CHAR] = n as u8;
    }
    let mut weights: PgVec<'_, u8> = PgVec::new_in(mcx);
    // the first weights as a word, the place of all of them, the text's place in `runs`
    let mut order: PgVec<'_, (u64, u32, u32, u32)> = mcx::vec_with_capacity_in(mcx, runs.len())?;
    for (i, r) in runs.iter().enumerate() {
        let (text, at) = (text_bytes(r.0), weights.len());
        if at + (CHAR + 1) * text.len() > WEIGHTS_MAX {
            return Ok(false);
        }
        if text.is_ascii() {
            // each entry is written whole and the next one starts behind its weights
            let mut end = at;
            mcx::pgvec_reserve(&mut weights, (CHAR + 1) * text.len())?;
            weights.resize(at + (CHAR + 1) * text.len(), 0);
            for &c in text {
                let w = &chars[c as usize];
                weights[end..end + CHAR + 1].copy_from_slice(w);
                end += w[CHAR] as usize;
            }
            weights.truncate(end);
        } else {
            first_level(text, &mut weights)?;
        }
        order.push((prefix(&weights[at..]), at as u32, (weights.len() - at) as u32, i as u32));
        if i % 1024 == 0 {
            interrupts()?;
        }
    }
    let of = |o: &(u64, u32, u32, u32)| &weights[o.1 as usize..(o.1 + o.2) as usize];
    let cmp = SortComparator::TextLocale(locale);
    ::pg_qsort::pg_qsort_arg_interruptible(
        &mut order,
        |a, b| {
            let c = a.0.cmp(&b.0).then_with(|| of(a).cmp(of(b))) as i32;
            Ok(if c == 0 && a.3 != b.3 { apply_cmp(cmp, runs[a.3 as usize].0, runs[b.3 as usize].0) } else { c })
        },
        interrupts,
    )?;
    let mut sorted: PgVec<'_, (Datum, u32, u32)> = mcx::vec_with_capacity_in(mcx, runs.len())?;
    sorted.extend(order.iter().map(|o| runs[o.3 as usize]));
    for (i, w) in sorted.windows(2).enumerate() {
        if apply_cmp(cmp, w[0].0, w[1].0) >= 0 {
            return Ok(false);
        }
        if i % 1024 == 0 {
            interrupts()?;
        }
    }
    runs.copy_from_slice(&sorted);
    Ok(true)
}

/// The value as a word whose unsigned order is the comparator's, equal words for equal values.
fn order_word(cmp: SortComparator) -> Option<fn(Datum) -> u64> {
    const SIGN: u64 = 1 << 63;
    // float8_cmp_internal: every NaN equal and highest, -0 equal to 0
    fn float(f: f64) -> u64 {
        if f.is_nan() {
            return u64::MAX;
        }
        let b = if f == 0.0 { 0 } else { f.to_bits() };
        if b & SIGN != 0 { !b } else { b | SIGN }
    }
    Some(match cmp {
        SortComparator::SignedI64 => |d| d.as_i64() as u64 ^ SIGN,
        SortComparator::Int32 => |d| d.as_i32() as i64 as u64 ^ SIGN,
        SortComparator::Int16 => |d| d.as_i16() as i64 as u64 ^ SIGN,
        SortComparator::Uint32 => |d| d.as_u32() as u64,
        SortComparator::Bool => |d| d.as_bool() as u64,
        SortComparator::Float32 => |d| float(d.as_f32() as f64),
        SortComparator::Float64 => |d| float(d.as_f64()),
        _ => return None,
    })
}

/// The payload of a varlena value under a four-byte header.
fn text_bytes<'a>(d: Datum) -> &'a [u8] {
    &crate::varlena_image(d)[4..]
}

/// The first eight bytes as a word in their order; a shorter value padded with zeros, which no text holds.
fn prefix(s: &[u8]) -> u64 {
    let mut b = [0u8; 8];
    let n = s.len().min(8);
    b[..n].copy_from_slice(&s[..n]);
    u64::from_be_bytes(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every comparator with a cheaper road, over 4,000 values of many and of few distinct ones: order and links are those
    /// of the sort a comparison at a time.
    #[test]
    fn the_cheap_roads_sort_as_the_comparisons_do() {
        let ctx = ::mcx::MemoryContext::new("scalar sort test");
        let mcx = ctx.mcx();
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let mut texts: Vec<Vec<u8>> = Vec::new();
        for few in [false, true] {
            for _ in 0..4_000 {
                let r = next();
                let s = match r % 3 {
                    _ if few => format!("model-{}", r % 40),
                    0 => format!("{}{:x}", "ab".repeat((r >> 8) as usize % 9), r >> 40),
                    // paths: letters of both cases and accents, punctuation the locale looks at last
                    _ => (0..(r >> 8) % 24).map(|i| ["a", "B", "b", "/", "-", "_", ".", " ", "\u{e9}", "e", "1", "Z"][(r >> (i % 11 * 5)) as usize % 12]).collect(),
                };
                let mut image = (((s.len() + 4) as u32) << 2).to_le_bytes().to_vec();
                image.extend_from_slice(s.as_bytes());
                texts.push(image);
            }
        }
        let floats = [f64::NAN, -f64::NAN, 0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, 1.5, -1.5, f64::MIN_POSITIVE, f64::MAX, f64::MIN];
        let locale = ["en_US.UTF-8", "en_US.utf8"].iter().find_map(|n| ::pg_locale::libc_locale_for_tests(n).ok()).expect("en_US libc locale required");
        let locale: &'static ::pg_locale::PgLocale = Box::leak(Box::new(locale));
        // values that share their abbreviated key, scales and forms of one value, specials
        let numerics: Vec<Vec<u8>> = (0..2_000)
            .map(|i| {
                let r = next();
                let (whole, part) = ((r >> 20) as i64 % 1_000_000, r % 10_000);
                let s = match i % 8 {
                    0 => ["NaN", "Infinity", "-Infinity", "0", "0.000", "-1", "1e90", "-1e90", "1e-300", "2e-300"][r as usize % 10].to_string(),
                    1 => format!("{}.{}", r % 5, "50".repeat(1 + (r >> 8) as usize % 12)),
                    2 => format!("12345678901234567890.{part:04}"),
                    3 => format!("-12345678901234567890.{part:04}"),
                    4 => whole.to_string(),
                    _ => format!("{}{whole}.{part:04}", if r >> 63 == 0 { "" } else { "-" }),
                };
                ::adt_numeric::numeric_in(&s, -1, None).unwrap().unwrap().as_bytes().to_vec()
            })
            .collect();
        let cases: [(SortComparator, &dyn Fn(u64, usize) -> Datum); 10] = [
            (SortComparator::Numeric, &|r, _| Datum::from_usize(numerics[r as usize % numerics.len()].as_ptr() as usize)),
            (SortComparator::SignedI64, &|r, i| Datum::from_i64(if i % 7 == 0 { i64::MIN } else { r as i64 })),
            (SortComparator::Int32, &|r, _| Datum::from_i32(r as i32)),
            (SortComparator::Int16, &|r, _| Datum::from_i16(r as i16)),
            (SortComparator::Uint32, &|r, _| Datum::from_u32(r as u32)),
            (SortComparator::Bool, &|r, _| Datum::from_bool(r % 2 == 1)),
            (SortComparator::Float64, &|r, i| Datum::from_f64(if i % 2 == 0 { floats[r as usize % floats.len()] } else { r as i64 as f64 / 1e9 })),
            (SortComparator::Float32, &|r, i| Datum::from_f32(if i % 2 == 0 { floats[r as usize % floats.len()] as f32 } else { r as i64 as f32 })),
            (SortComparator::TextC, &|_, _| Datum::from_i32(0)),
            (SortComparator::TextLocale(locale), &|_, _| Datum::from_i32(0)),
        ];
        for (cmp, make) in cases {
            for few in [false, true] {
                let input: Vec<Item> = (0..4_000usize)
                    .map(|i| {
                        let d = match cmp {
                            SortComparator::TextC | SortComparator::TextLocale(_) => Datum::from_usize(texts[i + 4_000 * few as usize].as_ptr() as usize),
                            _ => make(if few { next() % 50 } else { next() }, i),
                        };
                        (d, i as i32)
                    })
                    .collect();
                let (mut a, mut b) = (input.clone(), input);
                let mut la: Vec<i32> = (0..4_000).collect();
                let mut lb = la.clone();
                sort_by_cmp(&mut a, &mut la, |x, y| Ok(apply_cmp(cmp, x, y).cmp(&0)), || Ok(())).unwrap();
                assert!(sort_total(mcx, cmp, &mut b, &mut lb, || Ok(())).unwrap());
                let at = |v: &[Item]| v.iter().map(|i| i.1).collect::<Vec<_>>();
                assert_eq!(at(&a), at(&b), "{cmp:?} few {few}");
                // a link's target may differ inside a group; what is read of it is whether it ends the group
                let ends = |l: &[i32]| l.iter().enumerate().map(|(i, &t)| i as i32 == t).collect::<Vec<_>>();
                assert_eq!(ends(&la), ends(&lb), "{cmp:?} few {few}");
            }
        }
        // the weights' guess holds for these texts, else the case above took the comparisons
        let mut distinct = texts[..4_000].to_vec();
        distinct.sort_unstable();
        distinct.dedup();
        let mut runs: Vec<_> = distinct.iter().map(|t| (Datum::from_usize(t.as_ptr() as usize), 0, 1)).collect();
        assert!(sort_by_weights(mcx, locale, &mut runs, || Ok(())).unwrap());
        let mut one = [(Datum::from_i32(1), 0)];
        assert!(!sort_total(mcx, SortComparator::Uuid, &mut one, &mut [0], || Ok(())).unwrap());
    }
}
