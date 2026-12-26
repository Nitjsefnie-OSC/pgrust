//! The numeric varlena reads of agg_final.rs's mantissa hosts (`num_mantissa`, D4567's `num_mantissa_within`): a
//! datum's header parsed in place into its payload's digits.
use adt_numeric::{Num, NumericImage};
use gravity_abi::breaker::{NumDyn, NumNode, NUM_DYN_SCALE};
use types_error::PgResult;

use super::{mantissa_digits, mantissa_of, special_sign, wide_image, NO_MANTISSA};

/// D4567: a numeric varlena's mantissa at `scale` when its display scale is past `scale` but no digit lies below it (a
/// quotient exact at a sum's scale, shown at its larger select_div_scale scale); `NO_MANTISSA` where one does, and as
/// `num_mantissa` otherwise. # Safety — `datum` is a live varlena (1- or 4-byte header).
pub unsafe fn num_mantissa_within(datum: *const u8, scale: i64) -> i64 {
    datum_mantissa(datum, scale, true)
}

/// `num_mantissa`'s read; `within`: a display scale past `scale` too. # Safety — as `num_mantissa`.
pub(super) unsafe fn datum_mantissa(datum: *const u8, scale: i64, within: bool) -> i64 {
    let b0 = *datum;
    // a 1-byte header's payload is odd-aligned: `Num` reads 2-byte digits, so it is copied out (at most 126 bytes)
    let mut short = [0u16; 64];
    let bytes = if b0 & 1 != 0 {
        if b0 == 1 {
            return NO_MANTISSA;
        }
        let n = (b0 >> 1) as usize - 1;
        core::ptr::copy_nonoverlapping(datum.add(1), short.as_mut_ptr().cast::<u8>(), n);
        core::slice::from_raw_parts(short.as_ptr().cast::<u8>(), n)
    } else {
        let w = datum.cast::<u32>().read_unaligned();
        if w & 3 != 0 {
            return NO_MANTISSA;
        }
        core::slice::from_raw_parts(datum.add(4), (w >> 2) as usize - 4)
    };
    let num = Num::from_payload(bytes);
    match within && !num.is_special() && num.dscale() > scale as i32 {
        true => mantissa_digits(num, scale as i32),
        false => mantissa_of(num, scale as i32),
    }
}

/// A step's sum stays under 2^110, so 2^16 partial states of one group merge inside `NumDyn`'s range.
const DYN_STEP_LIMIT: u128 = 1 << 110;
/// A term's bound: 10^12 at `NUM_DYN_SCALE`.
const DYN_TERM_LIMIT: u128 = 10u128.pow(12 + NUM_DYN_SCALE as u32);
/// The base-10000 digits below the point at `NUM_DYN_SCALE`.
const DYN_FRACTION: i32 = NUM_DYN_SCALE as i32 / 4;
const POW10000: [u128; 9] = {
    let mut p = [1u128; 9];
    let mut i = 1;
    while i < 9 {
        p[i] = p[i - 1] * 10_000;
        i += 1;
    }
    p
};

enum DynTerm {
    /// The value at `NUM_DYN_SCALE` (under 10^32) and its display scale.
    Fin(i128, u64),
    /// numeric.c's special header word.
    Special(u16),
    /// A digit past the scale, or 10^12 and more.
    Side,
}

/// numeric.c's payload `x` as a `NumDyn` term.
#[inline(always)]
fn dyn_term(x: &[u8]) -> DynTerm {
    let mut d = x.chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]]));
    let h = d.next().unwrap_or(0xC000);
    let (neg, weight, dscale) = match h & 0xC000 {
        0xC000 => return DynTerm::Special(h),
        0x8000 => (h & 0x2000 != 0, if h & 0x0040 != 0 { (h | !0x3F) as i16 } else { (h & 0x3F) as i16 }, (h & 0x1F80) >> 7),
        s => (s == 0x4000, d.next().unwrap_or(0) as i16, h & 0x3FFF),
    };
    let last = weight as i32 - d.len() as i32 + 1 + DYN_FRACTION;
    if dscale as i64 > NUM_DYN_SCALE {
        return DynTerm::Side;
    }
    if d.len() == 0 {
        return DynTerm::Fin(0, dscale as u64);
    }
    // at most weight + 1 + DYN_FRACTION digits: eight
    if weight > 2 || last < 0 {
        return DynTerm::Side;
    }
    let low = d.len().saturating_sub(4);
    let (mut a, mut b) = (0u64, 0u64);
    for _ in low..d.len() {
        a = a * 10_000 + d.next().unwrap_or(0) as u64;
    }
    for v in d {
        b = b * 10_000 + v as u64;
    }
    let v = ((a as u128 * POW10000[low] + b as u128) * POW10000[last as usize]) as i128;
    DynTerm::Fin(if neg { -v } else { v }, dscale as u64)
}

/// The image of the `NumDyn` sum `v`, its display scale `dscale`.
fn dyn_image(v: i128, dscale: u64) -> PgResult<NumericImage> {
    if let Some(img) = adt_numeric::scaled_image(v, NUM_DYN_SCALE as i32, dscale as i32) {
        return Ok(img);
    }
    let top = (v >> 127) as u64;
    wide_image([v as u64, (v >> 64) as u64, top, top], NUM_DYN_SCALE, dscale as i64)
}

/// `f` over the value of `node`, a side value of a state whose largest display scale is `dscale`: a raw one is a part of
/// its sum, so its digits lie inside that. # Safety: `node` is live.
unsafe fn with_node<R>(node: *mut NumNode, dscale: u64, f: impl FnOnce(Num<'_>) -> PgResult<R>) -> PgResult<R> {
    match (*node).len as usize {
        0 => f(dyn_image(((*node).raw[1] as i128) << 64 | (*node).raw[0] as i128, dscale)?.num()),
        n => f(Num::from_payload(core::slice::from_raw_parts(node.add(1).cast::<u8>(), n))),
    }
}

/// Finite numeric payload `x` added to the side values of `s`: into the first, or a roomier one in its place. `false`:
/// `alloc` refused. # Safety: as `num_dyn_step`.
#[cold]
unsafe fn side_add(s: &mut NumDyn, x: &[u8], alloc: impl FnOnce(usize) -> *mut u8) -> PgResult<bool> {
    // the payload of a 1-byte header is odd-aligned, a `Num`'s digits are words
    let x: Vec<u16> = x.chunks_exact(2).map(|b| u16::from_ne_bytes([b[0], b[1]])).collect(); // alloc: Cold
    let x = core::slice::from_raw_parts(x.as_ptr().cast::<u8>(), 2 * x.len());
    let held = s.side();
    let held = if held.is_null() || !(*held).single() { core::ptr::null_mut() } else { held };
    let sum = if held.is_null() { None } else { Some(with_node(held, s.dscale(), |n| adt_numeric::numeric_add_common(n, Num::from_payload(x)))?) };
    let x = sum.as_ref().map_or(x, |v| v.payload());
    let mut node = held;
    if held.is_null() || x.len() > (*held).cap as usize {
        let cap = if held.is_null() { x.len().max(24) } else { 2 * x.len() }.next_multiple_of(8);
        node = alloc(core::mem::size_of::<NumNode>() + cap).cast::<NumNode>();
        if node.is_null() {
            return Ok(false);
        }
        node.write(NumNode { next: core::ptr::null_mut(), len: 0, cap: cap as u32, raw: [0; 2] });
        if held.is_null() {
            s.join(node, 1);
        } else {
            (*node).next = (*held).next;
            s.set_side(node, s.sides());
        }
    }
    core::ptr::copy_nonoverlapping(x.as_ptr(), node.add(1).cast::<u8>(), x.len());
    (*node).len = x.len() as u32;
    Ok(true)
}

/// Numeric payload `x` added to `s`; `alloc` gives a side value 8-aligned bytes of the statement's. `false`: it refused.
/// # Safety
/// The caller holds `s`, its side values live and no other state's: a step after a merge writes to a source's.
#[inline]
pub unsafe fn num_dyn_step(s: &mut NumDyn, x: &[u8], alloc: impl FnOnce(usize) -> *mut u8) -> PgResult<bool> {
    let term = dyn_term(x);
    add_term(s, term, x, alloc)
}

/// Numeric payload `x` times `m` added to `s`: `num_dyn_step` over numeric_mul's product, whose image is made only where
/// `s` cannot take the value as an integer. # Safety: as `num_dyn_step`.
#[inline]
pub unsafe fn num_dyn_step_times(s: &mut NumDyn, x: &[u8], m: i64, alloc: impl FnOnce(usize) -> *mut u8) -> PgResult<bool> {
    if let DynTerm::Fin(v, d) = dyn_term(x) {
        if let Some(v) = v.checked_mul(m as i128).filter(|v| v.unsigned_abs() < DYN_TERM_LIMIT) {
            return add_term(s, DynTerm::Fin(v, d), x, alloc);
        }
    }
    // the payload of a 1-byte header is odd-aligned, a `Num`'s digits are words
    let x: Vec<u16> = x.chunks_exact(2).map(|b| u16::from_ne_bytes([b[0], b[1]])).collect(); // alloc: Cold
    let x = Num::from_payload(core::slice::from_raw_parts(x.as_ptr().cast::<u8>(), 2 * x.len()));
    num_dyn_step(s, adt_numeric::numeric_mul_common(x, adt_numeric::int64_to_numeric(m).num())?.payload(), alloc)
}

/// `term`, read from payload `x`, added to `s`. # Safety: as `num_dyn_step`.
#[inline(always)]
unsafe fn add_term(s: &mut NumDyn, term: DynTerm, x: &[u8], alloc: impl FnOnce(usize) -> *mut u8) -> PgResult<bool> {
    s.n = s.n.wrapping_add(1);
    match term {
        DynTerm::Special(h) => {
            s.add_special(match h & 0xF000 { 0xD000 => super::SP_PINF, 0xF000 => super::SP_NINF, _ => super::SP_NAN } as u64);
            Ok(true)
        }
        _ if s.special() => Ok(true),
        DynTerm::Fin(v, d) => {
            let v = s.sum() + v;
            s.widen(d);
            if v.unsigned_abs() < DYN_STEP_LIMIT {
                s.set_sum(v);
                return Ok(true);
            }
            s.set_sum(0);
            side_add(s, dyn_image(v, s.dscale())?.payload(), alloc)
        }
        DynTerm::Side => side_add(s, x, alloc),
    }
}

/// The sum `s` holds as an image in place; `None`: `num_dyn_image` makes it (a special, side values, not the short form).
#[inline]
pub fn num_dyn_short(s: &NumDyn) -> Option<adt_numeric::ShortImage> {
    if s.special() || !s.side().is_null() {
        return None;
    }
    adt_numeric::scaled_short(s.sum(), NUM_DYN_SCALE as i32, s.dscale() as i32)
}

/// The sum `s` holds, or with `avg` its quotient by the count (`numeric_avg`'s).
/// # Safety
/// The side values of `s` are live.
pub unsafe fn num_dyn_image(s: &NumDyn, avg: bool) -> PgResult<NumericImage> {
    if s.special() {
        return Ok(NumericImage::special(special_sign(s.lo as i64).expect("a sum past its range is a side value")));
    }
    let mut v = dyn_image(s.sum(), s.dscale())?;
    s.each_side(&mut |node| {
        v = with_node(node, s.dscale(), |n| adt_numeric::numeric_add_common(v.num(), n))?;
        PgResult::Ok(())
    })?;
    if avg { adt_numeric::numeric_avg_div(v.num(), s.n as i64) } else { Ok(v) }
}
