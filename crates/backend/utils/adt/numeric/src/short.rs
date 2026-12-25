//! Products, quotients and casts of short numerics (four digits of NBASE at most) in 128-bit integers, written straight into
//! the packed image: the digits `mul_var`, `div_var` and `make_result_into` give, without their work space. Each function
//! says whether it served; the caller's general way takes the rest, the errors among it.

use crate::var::{make_result_into, NumericImage, VarView};
use crate::{
    numeric_can_be_short, select_div_scale, NumericDigit, DEC_DIGITS, NBASE, NUMERIC_DSCALE_MAX,
    NUMERIC_NEG, NUMERIC_POS,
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

/// `mag` times NBASE to the `exp`, negated if `neg`, with `dscale` as an image.
#[inline]
fn put(out: &mut NumericImage, neg: bool, mag: u128, exp: i32, dscale: i32) -> bool {
    let mut buf = [0 as NumericDigit; DIGITS];
    let mut at = DIGITS;
    let mut rest = mag;
    while rest > u64::MAX as u128 {
        let q = rest / E16;
        let mut low = (rest - q * E16) as u64;
        for _ in 0..4 {
            at -= 1;
            buf[at] = (low % NBASE as u64) as NumericDigit;
            low /= NBASE as u64;
        }
        rest = q;
    }
    let mut rest = rest as u64;
    while rest != 0 {
        at -= 1;
        buf[at] = (rest % NBASE as u64) as NumericDigit;
        rest /= NBASE as u64;
    }
    let weight = if mag == 0 { 0 } else { exp + (DIGITS - at) as i32 - 1 };
    let neg = neg && mag != 0;
    let mut end = DIGITS;
    while end > at && buf[end - 1] == 0 {
        end -= 1;
    }
    let digits = &buf[at..end];
    if numeric_can_be_short(dscale, weight) {
        out.set_short(neg, dscale, weight, digits);
        return true;
    }
    let sign = if neg { NUMERIC_NEG } else { NUMERIC_POS };
    make_result_into(VarView { ndigits: digits.len() as i32, weight, sign, dscale, digits }, out)
}

pub(crate) fn int(val: i64, out: &mut NumericImage) {
    put(out, val < 0, val.unsigned_abs() as u128, 0, 0);
}

pub(crate) fn mul(a: &VarView<'_>, b: &VarView<'_>, out: &mut NumericImage) -> bool {
    let (Some((x, ex)), Some((y, ey))) = (load(a), load(b)) else { return false };
    let dscale = a.dscale + b.dscale;
    dscale <= NUMERIC_DSCALE_MAX && put(out, a.sign != b.sign, x as u128 * y as u128, ex + ey, dscale)
}

/// Rounded half away from zero at PostgreSQL's scale for a quotient, as `div_var` with `round` and `exact`.
pub(crate) fn div(a: &VarView<'_>, b: &VarView<'_>, out: &mut NumericImage) -> bool {
    let (Some((x, ex)), Some((y @ 1.., ey))) = (load(a), load(b)) else { return false };
    let rscale = select_div_scale(*a, *b);
    let pad = -rscale & (DEC_DIGITS - 1);
    let pow = |n: i32| usize::try_from(n).ok().and_then(|n| POW10.get(n)).copied();
    let Some(n) = pow(rscale + DEC_DIGITS * (ex - ey)).and_then(|p| p.checked_mul(x as u128)) else { return false };
    let q = n / y as u128;
    let up = (n - q * y as u128) * 2 >= y as u128;
    let Some(mag) = (q + up as u128).checked_mul(POW10[pad as usize]) else { return false };
    put(out, a.sign != b.sign, mag, -(rscale + pad) / DEC_DIGITS, rscale)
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
        let (mut served, mut quotients) = (0, 0);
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
        }
        assert!(served > 100_000 && quotients > 50_000, "{served} products, {quotients} quotients served");
        for v in [0, 1, -1, 9999, 10_000, -10_000, 120_000_000, i64::MAX, i64::MIN] {
            let mut out = NumericImage::empty();
            int(v, &mut out);
            assert!(out == image(&crate::var::int64_to_var(v)), "{v}");
        }
    }
}
