//! Sums, products, quotients and casts of short numerics (four digits of NBASE at most) in 128-bit integers, written straight into
//! the packed image: the digits `mul_var`, `div_var` and `make_result_into` give, without their work space. Each function
//! says whether it served; the caller's general way takes the rest, the errors among it.

use crate::var::{make_result_into, short_header, NumericImage, VarView};
use crate::arith::div_scale;
use crate::ops::{is_valid_numeric_typmod, numeric_typmod_precision, numeric_typmod_scale};
use crate::{
    numeric_can_be_short, select_div_scale, Num, NumericDigit, DEC_DIGITS, NBASE, NUMERIC_DSCALE_MAX,
    NUMERIC_NEG, NUMERIC_POS, NUMERIC_SHORT, NUMERIC_SHORT_SIGN_MASK,
};

const E16: u128 = 10_000_000_000_000_000;
/// u128::MAX has 39 decimal digits.
const DIGITS: usize = 10;
const POW10: [u128; 39] = {
    let mut t = [1; 39];
    let mut i = 1;
    while i < 39 {
        t[i] = t[i - 1] * 10;
        i += 1;
    }
    t
};

/// `v`'s digits as one integer and the power of NBASE it counts, if it has four at most; `v` is finite.
#[inline]
fn load(v: &VarView<'_>) -> Option<(u64, i32)> {
    let d = v.digits.get(..v.ndigits as usize).filter(|d| d.len() <= 4)?;
    Some((d.iter().fold(0, |t, &x| t * NBASE as u64 + x as u64), v.weight - v.ndigits + 1))
}

/// `mag`'s digits, without zeros at either end, as `buf[at..end]`; `buf[DIGITS - 1]` counts ones.
#[inline(always)]
fn digits(mag: u128) -> ([NumericDigit; DIGITS], usize, usize) {
    let mut buf = [0 as NumericDigit; DIGITS];
    let mut at = DIGITS;
    let mut rest = mag;
    while rest > u64::MAX as u128 {
        let q = rest / E16;
        let low = (rest - q * E16) as u64;
        at -= 4;
        if low != 0 {
            let (high, low) = (low / 100_000_000, low % 100_000_000);
            for (i, two) in [high, low].into_iter().enumerate() {
                buf[at + 2 * i] = (two / NBASE as u64) as NumericDigit;
                buf[at + 2 * i + 1] = (two % NBASE as u64) as NumericDigit;
            }
        }
        rest = q;
    }
    let mut rest = rest as u64;
    while rest != 0 {
        at -= 1;
        buf[at] = (rest % NBASE as u64) as NumericDigit;
        rest /= NBASE as u64;
    }
    let mut end = DIGITS;
    while end > at && buf[end - 1] == 0 {
        end -= 1;
    }
    (buf, at, end)
}

/// `mag` times NBASE to the `exp`, negated if `neg`, with `dscale` as an image.
#[inline]
fn put(out: &mut NumericImage, neg: bool, mag: u128, exp: i32, dscale: i32) -> bool {
    let (buf, at, end) = digits(mag);
    let weight = if mag == 0 { 0 } else { exp + (DIGITS - at) as i32 - 1 };
    let neg = neg && mag != 0;
    let digits = &buf[at..end];
    if numeric_can_be_short(dscale, weight) {
        out.set_short(neg, dscale, weight, digits);
        return true;
    }
    let sign = if neg { NUMERIC_NEG } else { NUMERIC_POS };
    make_result_into(VarView { ndigits: digits.len() as i32, weight, sign, dscale, digits }, out)
}

/// `put` in place; `None`: not the short form.
#[inline]
fn image(neg: bool, mag: u128, exp: i32, dscale: i32) -> Option<ShortImage> {
    let (buf, at, end) = digits(mag);
    let weight = if mag == 0 { 0 } else { exp + (DIGITS - at) as i32 - 1 };
    if !numeric_can_be_short(dscale, weight) {
        return None;
    }
    let n = end - at;
    let mut words = [0u16; 16];
    let bytes = (((6 + 2 * n) as u32) << 2).to_ne_bytes();
    words[0] = u16::from_ne_bytes([bytes[0], bytes[1]]);
    words[1] = u16::from_ne_bytes([bytes[2], bytes[3]]);
    words[2] = short_header(neg && mag != 0, dscale, weight);
    for i in 0..n {
        words[3 + i] = buf[at + i] as u16;
    }
    Some(ShortImage { words, n: 3 + n })
}

/// A short form image in place.
pub struct ShortImage {
    words: [u16; 16],
    n: usize,
}

impl ShortImage {
    pub(crate) fn words(&self) -> &[u16] {
        &self.words[..self.n]
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        let w = self.words();
        // SAFETY: the words' own bytes
        unsafe { core::slice::from_raw_parts(w.as_ptr().cast::<u8>(), 2 * w.len()) }
    }
}

#[inline]
pub fn int_image(val: i64) -> ShortImage {
    let mut buf = [0u16; 16];
    let mut rest = val.unsigned_abs();
    // the digits, lowest first, without the zeros below them
    let (mut digits, mut n, mut len) = ([0u16; 5], 0, 0);
    while rest != 0 {
        let d = (rest % NBASE as u64) as u16;
        rest /= NBASE as u64;
        if n > 0 || d != 0 {
            digits[n] = d;
            n += 1;
        }
        len += 1;
    }
    let bytes = (((6 + 2 * n) as u32) << 2).to_ne_bytes();
    buf[0] = u16::from_ne_bytes([bytes[0], bytes[1]]);
    buf[1] = u16::from_ne_bytes([bytes[2], bytes[3]]);
    buf[2] = if val < 0 { NUMERIC_SHORT | NUMERIC_SHORT_SIGN_MASK } else { NUMERIC_SHORT } | (len as u16).saturating_sub(1);
    for i in 0..n {
        buf[3 + i] = digits[n - 1 - i];
    }
    ShortImage { words: buf, n: 3 + n }
}

/// `val` times 10 to the -`scale` at display scale `dscale`, which no digit of it lies past; `None`: past the format or
/// the 128 bits.
pub fn scaled_image(val: i128, scale: i32, dscale: i32) -> Option<NumericImage> {
    let pad = -scale & (DEC_DIGITS - 1);
    let mag = val.unsigned_abs().checked_mul(POW10[pad as usize])?;
    let mut out = NumericImage::empty();
    put(&mut out, val < 0, mag, -(scale + pad) / DEC_DIGITS, dscale).then_some(out)
}

/// `scaled_image` in place; `None`: past the format, the 128 bits or the short form.
#[inline]
pub fn scaled_short(val: i128, scale: i32, dscale: i32) -> Option<ShortImage> {
    let pad = -scale & (DEC_DIGITS - 1);
    let mag = val.unsigned_abs().checked_mul(POW10[pad as usize])?;
    image(val < 0, mag, -(scale + pad) / DEC_DIGITS, dscale)
}

/// `v` rounded half away from zero, if its whole part has four digits at most; `v` is finite.
#[inline]
pub(crate) fn to_int(v: &VarView<'_>) -> Option<i64> {
    if v.weight > 3 {
        return None;
    }
    let digits = v.digits.get(..v.ndigits as usize)?;
    let at = |i: i32| usize::try_from(i).ok().and_then(|i| digits.get(i)).map_or(0, |&d| d as i64);
    let whole = (0..=v.weight).fold(0, |t, i| t * NBASE as i64 + at(i));
    let mag = whole + (at(v.weight + 1) >= NBASE as i64 / 2) as i64;
    Some(if v.sign == NUMERIC_NEG { -mag } else { mag })
}

/// `num` under the length coercion `typmod`, as `numeric_apply_typmod`; `None`: it is not short, the coercion raises, or
/// the typmod rounds left of the point or is none.
#[inline]
pub fn short_typmod(num: Num<'_>, typmod: i32) -> Option<ShortImage> {
    let (precision, scale) = (numeric_typmod_precision(typmod), numeric_typmod_scale(typmod));
    if num.is_special() || !is_valid_numeric_typmod(typmod) || scale < 0 {
        return None;
    }
    let v = num.view();
    let digits = v.digits.get(..v.ndigits as usize)?;
    let at = |i: i32| digits.get(i as usize).map_or(0, |&d| d as u64);
    // the digits of NBASE that hold the scale's last decimal, all of them kept
    let places = (scale + DEC_DIGITS - 1) / DEC_DIGITS;
    let keep = v.weight + 1 + places;
    if !(0..=4).contains(&keep) {
        return None;
    }
    let mag = (0..keep).fold(0, |t, i| t * NBASE as u64 + at(i));
    // half away from zero: the first decimal dropped decides
    let mag = match POW10[(places * DEC_DIGITS - scale) as usize] as u64 {
        1 => mag + (at(keep) >= NBASE as u64 / 2) as u64,
        unit => (mag + unit / 2) / unit * unit,
    };
    if POW10.get((precision - scale + places * DEC_DIGITS) as usize).is_some_and(|&end| mag as u128 >= end) {
        return None;
    }
    image(v.sign == NUMERIC_NEG, mag as u128, -places, scale)
}

/// The four operations of `short_op`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
}

/// `a` and `b` under `op` as the operators give it; `None`: an operand or the result is not short, or the operator raises.
#[inline]
pub fn short_op(op: Op, a: Num<'_>, b: Num<'_>) -> Option<ShortImage> {
    if a.is_special() || b.is_special() {
        return None;
    }
    let (a, b) = (&a.view(), &b.view());
    let (neg, mag, exp, dscale) = match op {
        Op::Add | Op::Sub => sum(a, b, op == Op::Sub)?,
        Op::Mul => product(a, b)?,
        Op::Div => quotient(a, b)?,
    };
    image(neg, mag, exp, dscale)
}

/// `num` as an integer, rounded as its casts round, if its whole part has four digits at most.
#[inline]
pub fn short_int(num: Num<'_>) -> Option<i64> {
    if num.is_special() { None } else { to_int(&num.view()) }
}

/// Sign, magnitude, exponent and display scale of a result, as `put` takes them.
type Parts = (bool, u128, i32, i32);

#[inline]
fn sum(a: &VarView<'_>, b: &VarView<'_>, minus: bool) -> Option<Parts> {
    let ((x, ex), (y, ey)) = (load(a)?, load(b)?);
    let exp = ex.min(ey);
    let at = |mag: u64, e: i32, neg: bool| {
        let v = POW10.get((e - exp) as usize * DEC_DIGITS as usize)?.checked_mul(mag as u128)?;
        // two of them stay within an i128
        i128::try_from(v).ok().filter(|v| *v < 1 << 126).map(|v| if neg { -v } else { v })
    };
    let v = at(x, ex, a.sign == NUMERIC_NEG)? + at(y, ey, (b.sign == NUMERIC_NEG) != minus)?;
    Some((v < 0, v.unsigned_abs(), exp, a.dscale.max(b.dscale)))
}

#[inline]
fn product(a: &VarView<'_>, b: &VarView<'_>) -> Option<Parts> {
    let ((x, ex), (y, ey)) = (load(a)?, load(b)?);
    let dscale = a.dscale + b.dscale;
    (dscale <= NUMERIC_DSCALE_MAX).then_some((a.sign != b.sign, x as u128 * y as u128, ex + ey, dscale))
}

/// Rounded half away from zero at PostgreSQL's scale for a quotient, as `div_var` with `round` and `exact`.
#[inline]
fn quotient(a: &VarView<'_>, b: &VarView<'_>) -> Option<Parts> {
    let ((x, ex), (y @ 1.., ey)) = (load(a)?, load(b)?) else { return None };
    divide(a.sign != b.sign, x, y, DEC_DIGITS * (ex - ey), select_div_scale(*a, *b))
}

/// `x / y` times 10 to the `shift` at scale `rscale`; `y` is not 0.
#[inline]
fn divide(neg: bool, x: u64, y: u64, shift: i32, rscale: i32) -> Option<Parts> {
    let pad = -rscale & (DEC_DIGITS - 1);
    let n = POW10.get(usize::try_from(rscale + shift).ok()?)?.checked_mul(x as u128)?;
    let q = n / y as u128;
    let up = (n - q * y as u128) * 2 >= y as u128;
    let mag = (q + up as u128).checked_mul(POW10[pad as usize])?;
    Some((neg, mag, -(rscale + pad) / DEC_DIGITS, rscale))
}

/// The quotient of `x` and `y` cast to numeric; `None`: `y` is 0, or the result is past the short form or the 128 bits.
#[inline]
pub fn int_quotient(x: i64, y: i64) -> Option<ShortImage> {
    let first = |mut v: u64| {
        let mut weight = 0;
        while v >= NBASE as u64 {
            v /= NBASE as u64;
            weight += 1;
        }
        (weight, v as NumericDigit)
    };
    let (a, b @ 1..) = (x.unsigned_abs(), y.unsigned_abs()) else { return None };
    let (neg, mag, exp, dscale) = divide((x < 0) != (y < 0), a, b, 0, div_scale(first(a), first(b), 0))?;
    image(neg, mag, exp, dscale)
}

pub(crate) fn mul(a: &VarView<'_>, b: &VarView<'_>, out: &mut NumericImage) -> bool {
    product(a, b).is_some_and(|(neg, mag, exp, dscale)| put(out, neg, mag, exp, dscale))
}

pub(crate) fn div(a: &VarView<'_>, b: &VarView<'_>, out: &mut NumericImage) -> bool {
    quotient(a, b).is_some_and(|(neg, mag, exp, dscale)| put(out, neg, mag, exp, dscale))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{div_var, mul_var, NumericVar};

    fn image(v: &NumericVar) -> NumericImage {
        let mut out = NumericImage::empty();
        assert!(make_result_into(v.view(), &mut out));
        out
    }

    /// Every result served here is the general way's, bit for bit; short operands are served.
    #[test]
    fn short_numerics_compute_as_long_ones() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let (mut served, mut quotients, mut whole, mut sums, mut fitted) = (0, 0, 0, 0, 0);
        for round in 0..200_000 {
            let mut text = |n: u64| {
                let mag = next() % 10u64.pow((n % 17) as u32);
                let scale = (next() % 20) as usize;
                let s = format!("{mag:0w$}", w = scale + 1);
                let sign = if next() % 4 == 0 { "-" } else { "" };
                format!("{sign}{}.{}", &s[..s.len() - scale], &s[s.len() - scale..])
            };
            let (a, b) = (text(round), text(round / 17));
            let parse = |s: &str| crate::numeric_in(s, -1, None).unwrap().unwrap();
            let (a, b) = (parse(&a), parse(&b));
            let (x, y) = (a.num().view(), b.num().view());
            let mut out = NumericImage::empty();
            if mul(&x, &y, &mut out) {
                let mut r = NumericVar::new();
                mul_var(x, y, &mut r, x.dscale + y.dscale);
                assert!(out == image(&r), "{x:?} * {y:?}");
                served += 1;
            }
            if div(&x, &y, &mut out) {
                let mut r = NumericVar::new();
                div_var(x, y, &mut r, select_div_scale(x, y), true, true).unwrap();
                assert!(out == image(&r), "{x:?} / {y:?}");
                quotients += 1;
            }
            for op in [Op::Add, Op::Sub, Op::Mul, Op::Div] {
                let Some(img) = short_op(op, a.num(), b.num()) else { continue };
                let general = match op {
                    Op::Add => crate::numeric_add_common(a.num(), b.num()),
                    Op::Sub => crate::numeric_sub_common(a.num(), b.num()),
                    Op::Mul => crate::numeric_mul_common(a.num(), b.num()),
                    Op::Div => crate::numeric_div_common(a.num(), b.num()),
                };
                assert_eq!(img.as_bytes(), general.unwrap().as_bytes(), "{op:?}: {x:?}, {y:?}");
                sums += matches!(op, Op::Add | Op::Sub) as u32;
            }
            // every precision from 1 to 40, scales from -2 to 21
            let typmod = (((round % 40 + 1) << 16 | ((round / 40 % 24) as i64 - 2) as u64 & 0x7ff) + 4) as i32;
            if let Some(img) = short_typmod(a.num(), typmod) {
                assert_eq!(img.as_bytes(), crate::numeric_apply_typmod(a.num(), typmod).unwrap().as_bytes(), "{x:?} under {typmod}");
                fitted += 1;
            }
            if let Some(v) = to_int(&x) {
                let mut r = NumericVar::from_view(x);
                r.round(0);
                r.strip();
                assert!(image(&crate::var::int64_to_var(v)) == image(&r), "{x:?} is not {v}");
                whole += 1;
            }
        }
        assert!(served > 100_000 && quotients > 50_000 && whole > 100_000 && sums > 200_000 && fitted > 60_000, "{fitted} coercions, {sums} sums, {served} products, {quotients} quotients, {whole} casts served");
        let ints = [0, 1, -1, 3, 7, 9999, 10_000, 10_001, 99_999_999, 100_000_000, i64::MAX, i64::MIN];
        let mut of_ints = 0;
        for (x, y) in ints.iter().flat_map(|&x| ints.map(|y| (x, y))).chain((0..200_000).map(|i| ((next() >> (i % 64)) as i64, (next() >> (i / 64 % 64)) as i64))) {
            let general = crate::numeric_div_common(crate::int64_to_numeric(x).num(), crate::int64_to_numeric(y).num());
            let Some(img) = int_quotient(x, y) else { continue };
            assert_eq!(img.as_bytes(), general.unwrap().as_bytes(), "{x} / {y}");
            of_ints += 1;
        }
        assert!(of_ints > 150_000, "{of_ints} quotients of integers served");
        for (v, scale, dscale) in [(0, 3, 3), (1, 0, 0), (-1, 20, 20), (120_000, 4, 9), (-5_000_050, 5, 5), (i128::MAX / 1000, 3, 7), (i64::MIN as i128, 1, 1), (10i128.pow(30), 20, 20)] {
            let mut r = NumericVar::new();
            crate::var::int128_to_var(v * 10i128.pow((-scale & 3) as u32), &mut r);
            if v != 0 {
                r.weight -= (scale + 3) / 4;
            }
            r.dscale = dscale;
            assert!(scaled_image(v, scale, dscale) == Some(image(&r)), "{v} at {scale}");
            assert!(scaled_short(v, scale, dscale).is_some_and(|s| s.as_bytes() == image(&r).as_bytes()), "{v} at {scale} in place");
        }
        for i in 0..100_000 {
            let v = ((next() as u128) << 64 | next() as u128) as i128 >> (i % 127) as u32;
            let v = if i % 3 == 0 { v / E16 as i128 * E16 as i128 } else { v };
            let scale = (next() % 24) as i32;
            let (whole, short) = (scaled_image(v, scale, scale), scaled_short(v, scale, scale));
            assert_eq!(whole.as_ref().map(|w| w.as_bytes()), short.as_ref().map(|s| s.as_bytes()), "{v} at {scale}");
            let mut r = NumericVar::new();
            crate::var::int128_to_var(v, &mut r);
            let ten = crate::numeric_in(&format!("1e-{scale}"), -1, None).unwrap().unwrap();
            assert!(whole.is_none_or(|w| w == crate::numeric_mul_common(image(&r).num(), ten.num()).unwrap()), "{v} at {scale}");
        }
        let near = |v: i64| [v, -v, v - 1, 1 - v, v + 1];
        for v in (0..19).flat_map(|p| near(10i64.pow(p))).chain([0, 120_000_000, 100_010_000, i64::MAX, i64::MIN]).chain((0..10_000).map(|i| (next() >> (i % 64)) as i64)) {
            assert!(crate::int64_to_numeric(v) == image(&crate::var::int64_to_var(v)), "{v}");
        }
    }
}
