use ::mcx::{Allocator, Mcx};
use stringinfo::StringInfo;
use types_error::PgResult;

use crate::arith::{add_var, cmp_var, div_var, mul_var, select_div_scale, sub_var};
use crate::math::sqrt_var;
use crate::ops::numeric_avg_div;
use crate::var::{int128_to_var, int64_to_var, make_result, NumericImage, NumericVar, VarView};
use crate::{Num, NumericDigit, NBASE, NUMERIC_NEG, NUMERIC_POS};

/// C's NumericSumAccum: 32-bit digit limbs with lazy carry, positive and
/// negative inputs accumulated separately. Digit buffers live in the agg
/// context the state itself occupies (C pallocs them in agg_context and
/// pfrees on rescale), so the state stays drop-free — every method taking
/// `Mcx` must get that same context.
///
/// Until a sum needs more than 128 bits it is one integer in the state itself,
/// with no limbs: a grouped sum of small groups keeps nothing beside its state.
pub struct NumericSumAccum {
    ndigits: i32,
    /// The first limb's weight; while `!wide` the base-NBASE fraction digits `sum.int` holds.
    weight: i32,
    dscale: i32,
    num_uncarried: i16,
    have_carry_space: bool,
    /// The sum is in limbs, not in `sum.int`.
    wide: bool,
    sum: Sum,
}

#[repr(C)]
union Sum {
    /// The sum times NBASE^weight, an i128 in two halves (low, high): the state keeps 8-byte alignment.
    int: [u64; 2],
    /// The positive inputs' `ndigits` limbs, then the negative ones', in one block.
    digits: *mut i32,
}

const _: () = assert!(core::mem::size_of::<NumericSumAccum>() == 32);

fn halves(v: i128) -> [u64; 2] {
    [v as u64, (v >> 64) as u64]
}

fn whole([lo, hi]: [u64; 2]) -> i128 {
    (((hi as u128) << 64) | lo as u128) as i128
}

/// NBASE to the powers an i128 can take (10^36 < 2^127).
const NBASE_POW: [i128; 10] = {
    let mut t = [1i128; 10];
    let mut i = 1;
    while i < t.len() {
        t[i] = t[i - 1] * NBASE as i128;
        i += 1;
    }
    t
};

/// `v` times NBASE^`by`, if an i128 holds it.
fn shifted(v: i128, by: i32) -> Option<i128> {
    if by == 0 || v == 0 {
        return Some(v);
    }
    v.checked_mul(*NBASE_POW.get(by as usize)?)
}

/// `val`'s digits as one integer, if an i128 is sure to hold them.
fn digits_int(val: VarView<'_>) -> Option<i128> {
    if val.digits.len() > 9 {
        return None;
    }
    // four digits at a time fit 64 bits
    let mut v = 0i128;
    for c in val.digits.chunks(4) {
        let c4 = c.iter().fold(0u64, |a, &d| a * NBASE as u64 + d as u64);
        v = v * NBASE_POW[c.len()] + c4 as i128;
    }
    Some(if val.sign == NUMERIC_NEG { -v } else { v })
}

const _: () = assert!(!core::mem::needs_drop::<NumericSumAccum>());

impl Default for NumericSumAccum {
    fn default() -> Self {
        NumericSumAccum::new()
    }
}

fn alloc_zeroed_digits(mcx: Mcx<'_>, n: usize) -> PgResult<*mut i32> {
    let layout = core::alloc::Layout::array::<i32>(n).expect("digit buffer layout");
    let raw: core::ptr::NonNull<u8> = mcx
        .allocate(layout)
        .map_err(|_| mcx.oom(layout.size()))?
        .cast();
    let p = raw.as_ptr().cast::<i32>();
    // SAFETY: fresh allocation of n i32 slots.
    unsafe { core::ptr::write_bytes(p, 0, n) };
    Ok(p)
}

impl NumericSumAccum {
    pub fn new() -> NumericSumAccum {
        NumericSumAccum {
            ndigits: 0,
            weight: 0,
            dscale: 0,
            num_uncarried: 0,
            have_carry_space: false,
            wide: false,
            sum: Sum { int: [0; 2] },
        }
    }

    /// `val` added to the integer; false, the sum as before, when it does not fit.
    #[inline]
    fn add_int(&mut self, val: VarView<'_>) -> bool {
        // SAFETY: `!wide`, the caller's check, is what makes `int` the live field.
        let sum = whole(unsafe { self.sum.int });
        let rscale = val.ndigits - val.weight - 1;
        let to = self.weight.max(rscale);
        let new = (|| {
            let v = shifted(digits_int(val)?, to - rscale)?;
            shifted(sum, to - self.weight)?.checked_add(v)
        })();
        let Some(new) = new else { return false };
        self.sum.int = halves(new);
        self.weight = to;
        self.dscale = self.dscale.max(val.dscale);
        true
    }

    /// The integer as a numeric.
    fn int_var(&self, result: &mut NumericVar) {
        // SAFETY: as `add_int`.
        int128_to_var(whole(unsafe { self.sum.int }), result);
        result.weight -= self.weight;
        result.dscale = self.dscale;
        result.strip();
    }

    /// The integer moved to limbs.
    #[cold]
    fn widen(&mut self, mcx: Mcx<'_>) -> PgResult<()> {
        let mut v = NumericVar::new();
        self.int_var(&mut v);
        *self = NumericSumAccum { wide: true, sum: Sum { digits: core::ptr::null_mut() }, ..NumericSumAccum::new() };
        self.add(mcx, v.view())
    }

    #[inline]
    fn pos(&mut self) -> &mut [i32] {
        if self.ndigits == 0 {
            return &mut [];
        }
        // SAFETY: non-zero ndigits implies `wide` and a live same-arena block of twice that
        // length (alloc_zeroed_digits in rescale); sole access path.
        unsafe { core::slice::from_raw_parts_mut(self.sum.digits, self.ndigits as usize) }
    }

    #[inline]
    fn neg(&mut self) -> &mut [i32] {
        if self.ndigits == 0 {
            return &mut [];
        }
        // SAFETY: as `pos`.
        unsafe { core::slice::from_raw_parts_mut(self.sum.digits.add(self.ndigits as usize), self.ndigits as usize) }
    }

    pub fn reset(&mut self) {
        if !self.wide {
            *self = NumericSumAccum::new();
            return;
        }
        self.dscale = 0;
        self.pos().fill(0);
        self.neg().fill(0);
        self.num_uncarried = 0;
    }

    /// C `accum_sum_add`; `mcx` is the owning agg context (rescale target).
    pub fn add(&mut self, mcx: Mcx<'_>, val: VarView<'_>) -> PgResult<()> {
        if !self.wide {
            if self.add_int(val) {
                return Ok(());
            }
            self.widen(mcx)?;
        }
        if self.num_uncarried == NBASE as i16 - 1 {
            self.carry();
        }

        self.rescale(mcx, val)?;

        let start = (self.weight - val.weight) as usize;
        let accum_digits = if val.sign == NUMERIC_POS {
            self.pos()
        } else {
            self.neg()
        };
        for (i, &d) in val.digits.iter().enumerate() {
            accum_digits[start + i] += d as i32;
        }

        self.num_uncarried += 1;
        Ok(())
    }

    fn carry(&mut self) {
        if self.num_uncarried == 0 {
            return;
        }

        let ndigits = self.ndigits as usize;
        debug_assert!(ndigits == 0 || (self.pos()[0] == 0 && self.neg()[0] == 0));

        let mut spilled = false;
        for sign in 0..2 {
            let digits = if sign == 0 { self.pos() } else { self.neg() };
            let mut newdig = 0i32;
            let mut carry = 0i32;
            for i in (0..ndigits).rev() {
                newdig = digits[i] + carry;
                if newdig >= NBASE {
                    carry = newdig / NBASE;
                    newdig -= carry * NBASE;
                } else {
                    carry = 0;
                }
                digits[i] = newdig;
            }
            if newdig > 0 {
                spilled = true;
            }
        }
        if spilled {
            self.have_carry_space = false;
        }

        self.num_uncarried = 0;
    }

    fn rescale(&mut self, mcx: Mcx<'_>, val: VarView<'_>) -> PgResult<()> {
        let old_weight = self.weight;
        let old_ndigits = self.ndigits;
        let mut accum_weight = old_weight;
        let mut accum_ndigits = old_ndigits;

        if val.weight >= accum_weight {
            accum_weight = val.weight + 1;
            accum_ndigits += accum_weight - old_weight;
        } else if !self.have_carry_space {
            accum_weight += 1;
            accum_ndigits += 1;
        }

        let accum_rscale = accum_ndigits - accum_weight - 1;
        let val_rscale = val.ndigits - val.weight - 1;
        if val_rscale > accum_rscale {
            accum_ndigits += val_rscale - accum_rscale;
        }

        if accum_ndigits != old_ndigits || accum_weight != old_weight {
            let weightdiff = (accum_weight - old_weight) as usize;

            let new = alloc_zeroed_digits(mcx, 2 * accum_ndigits as usize)?;
            if old_ndigits > 0 {
                let old_n = old_ndigits as usize;
                // SAFETY: a fresh block of twice accum_ndigits >= weightdiff +
                // old_ndigits slots; the old block was allocated from this
                // same context by alloc_zeroed_digits and is not read again.
                unsafe {
                    core::ptr::copy_nonoverlapping(self.sum.digits, new.add(weightdiff), old_n);
                    core::ptr::copy_nonoverlapping(
                        self.sum.digits.add(old_n),
                        new.add(accum_ndigits as usize + weightdiff),
                        old_n,
                    );
                    let old = core::alloc::Layout::array::<i32>(2 * old_n)
                        .expect("digit buffer layout");
                    mcx.deallocate(core::ptr::NonNull::new_unchecked(self.sum.digits.cast()), old);
                }
            }
            self.sum.digits = new;

            self.weight = accum_weight;
            self.ndigits = accum_ndigits;

            debug_assert!(self.pos()[0] == 0 && self.neg()[0] == 0);
            self.have_carry_space = true;
        }

        if val.dscale > self.dscale {
            self.dscale = val.dscale;
        }
        Ok(())
    }

    /// C `accum_sum_final`.
    pub fn finalize(&mut self, result: &mut NumericVar) {
        if !self.wide {
            self.int_var(result);
            return;
        }
        if self.ndigits == 0 {
            result.set_zero();
            result.dscale = 0;
            return;
        }

        self.carry();

        let mut pos_var = NumericVar::new();
        pos_var.alloc(self.ndigits);
        pos_var.weight = self.weight;
        pos_var.dscale = self.dscale;
        pos_var.sign = NUMERIC_POS;

        let mut neg_var = NumericVar::new();
        neg_var.alloc(self.ndigits);
        neg_var.weight = self.weight;
        neg_var.dscale = self.dscale;
        neg_var.sign = NUMERIC_NEG;

        {
            let pd = pos_var.digits_mut();
            for (dst, src) in pd.iter_mut().zip(self.pos().iter()) {
                debug_assert!(*src < NBASE);
                *dst = *src as NumericDigit;
            }
        }
        {
            let nd = neg_var.digits_mut();
            for (dst, src) in nd.iter_mut().zip(self.neg().iter()) {
                debug_assert!(*src < NBASE);
                *dst = *src as NumericDigit;
            }
        }

        add_var(pos_var.view(), neg_var.view(), result);
        result.strip();
    }

    /// C `accum_sum_copy`.
    pub fn copy_from(&mut self, mcx: Mcx<'_>, src: &mut NumericSumAccum) -> PgResult<()> {
        *self = NumericSumAccum { sum: Sum { int: [0; 2] }, ..*src };
        if !src.wide {
            // SAFETY: `!wide`: `int` is the live field.
            self.sum.int = unsafe { src.sum.int };
            return Ok(());
        }
        let n = src.ndigits as usize;
        self.sum.digits = core::ptr::null_mut();
        if n > 0 {
            self.sum.digits = alloc_zeroed_digits(mcx, 2 * n)?;
            // SAFETY: a fresh 2n-slot block; src's block lives per the arena
            // contract.
            unsafe { core::ptr::copy_nonoverlapping(src.sum.digits, self.sum.digits, 2 * n) };
        }
        Ok(())
    }

    /// C `accum_sum_combine`.
    pub fn combine(&mut self, mcx: Mcx<'_>, other: &mut NumericSumAccum) -> PgResult<()> {
        let mut tmp = NumericVar::new();
        other.finalize(&mut tmp);
        self.add(mcx, tmp.view())
    }
}

/// C's NumericAggState, 64 bytes where C's is 136: a grouped sum keeps one a
/// group, and few read what `Rare` holds.
pub struct NumericAggState {
    pub n: i64,
    pub sum_x: NumericSumAccum,
    pub max_scale_count: i64,
    pub max_scale: i32,
    pub calc_sum_x2: bool,
    /// In the state's own agg context, made at the first use; null: all zero.
    rare: *mut Rare,
}

/// The sum of squares (`calc_sum_x2`: variance and stddev) and the NaN,
/// +infinity and -infinity inputs' counts.
#[derive(Default)]
struct Rare {
    sum_x2: NumericSumAccum,
    nan_count: i64,
    pinf_count: i64,
    ninf_count: i64,
}

const _: () = assert!(!core::mem::needs_drop::<NumericAggState>() && !core::mem::needs_drop::<Rare>());
const _: () = assert!(core::mem::size_of::<NumericAggState>() == 64);

impl NumericAggState {
    pub fn new(calc_sum_x2: bool) -> NumericAggState {
        NumericAggState {
            n: 0,
            sum_x: NumericSumAccum::new(),
            max_scale_count: 0,
            max_scale: 0,
            calc_sum_x2,
            rare: core::ptr::null_mut(),
        }
    }

    fn rare(&self) -> Option<&Rare> {
        // SAFETY: null or `rare_mut`'s block, live as long as the state.
        unsafe { self.rare.as_ref() }
    }

    fn rare_mut(&mut self, mcx: Mcx<'_>) -> PgResult<&mut Rare> {
        if self.rare.is_null() {
            let layout = core::alloc::Layout::new::<Rare>();
            let p = mcx.allocate(layout).map_err(|_| mcx.oom(layout.size()))?.cast::<Rare>();
            // SAFETY: a fresh allocation of the exact layout.
            unsafe { p.write(Rare::default()) };
            self.rare = p.as_ptr();
        }
        // SAFETY: as `rare`; reached through the state alone.
        Ok(unsafe { &mut *self.rare })
    }

    /// The NaN, +infinity and -infinity inputs so far.
    pub fn special_counts(&self) -> [i64; 3] {
        self.rare().map_or([0; 3], |r| [r.nan_count, r.pinf_count, r.ninf_count])
    }

    fn add_special_counts(&mut self, mcx: Mcx<'_>, by: [i64; 3]) -> PgResult<()> {
        if by != [0; 3] {
            let r = self.rare_mut(mcx)?;
            r.nan_count += by[0];
            r.pinf_count += by[1];
            r.ninf_count += by[2];
        }
        Ok(())
    }

    fn finalize_x2(&mut self, result: &mut NumericVar) {
        // SAFETY: as `rare_mut`.
        match unsafe { self.rare.as_mut() } {
            Some(r) => r.sum_x2.finalize(result),
            None => NumericSumAccum::new().finalize(result),
        }
    }

    pub fn total_count(&self) -> i64 {
        self.n + self.special_counts().iter().sum::<i64>()
    }
}

/// The three counts one special input `val` moves by `by`.
fn special(val: Num<'_>, by: i64) -> [i64; 3] {
    if val.is_pinf() {
        [0, by, 0]
    } else if val.is_ninf() {
        [0, 0, by]
    } else {
        [by, 0, 0]
    }
}

/// `mcx` is the agg context owning the state (C `state->agg_context`).
pub fn do_numeric_accum(
    state: &mut NumericAggState,
    mcx: Mcx<'_>,
    newval: Num<'_>,
) -> PgResult<()> {
    if newval.is_special() {
        state.add_special_counts(mcx, special(newval, 1))?;
        return Ok(());
    }

    let x = newval.view();

    // Track the highest input dscale seen (inverse-transition support).
    if x.dscale > state.max_scale {
        state.max_scale = x.dscale;
        state.max_scale_count = 1;
    } else if x.dscale == state.max_scale {
        state.max_scale_count += 1;
    }

    if state.calc_sum_x2 {
        let mut x2 = NumericVar::new();
        mul_var(x, x, &mut x2, x.dscale * 2);
        state.n += 1;
        state.sum_x.add(mcx, x)?;
        state.rare_mut(mcx)?.sum_x2.add(mcx, x2.view())?;
    } else {
        state.n += 1;
        state.sum_x.add(mcx, x)?;
    }
    Ok(())
}

/// `Ok(false)` = un-aggregation impossible (C's re-aggregate signal).
pub fn do_numeric_discard(
    state: &mut NumericAggState,
    mcx: Mcx<'_>,
    newval: Num<'_>,
) -> PgResult<bool> {
    if newval.is_special() {
        state.add_special_counts(mcx, special(newval, -1))?;
        return Ok(true);
    }

    let x = newval.view();

    if x.dscale == state.max_scale {
        if state.max_scale_count > 1 || state.max_scale == 0 {
            state.max_scale_count -= 1;
        } else if state.n == 1 {
            state.max_scale = 0;
            state.max_scale_count = 0;
        } else {
            // Correct new max_scale is unknowable; force re-aggregation.
            return Ok(false);
        }
    }

    let x2 = if state.calc_sum_x2 {
        let mut x2 = NumericVar::new();
        mul_var(x, x, &mut x2, x.dscale * 2);
        Some(x2)
    } else {
        None
    };

    state.n -= 1;
    if state.n > 0 {
        let mut neg_x = x;
        neg_x.sign = if x.sign == NUMERIC_POS {
            NUMERIC_NEG
        } else {
            NUMERIC_POS
        };
        state.sum_x.add(mcx, neg_x)?;

        if let Some(x2) = x2 {
            let mut v = x2.view();
            v.sign = NUMERIC_NEG;
            state.rare_mut(mcx)?.sum_x2.add(mcx, v)?;
        }
    } else {
        debug_assert_eq!(state.n, 0);
        state.sum_x.reset();
        if state.calc_sum_x2 {
            state.rare_mut(mcx)?.sum_x2.reset();
        }
    }

    Ok(true)
}

// C numeric.c:7843/7859 numericvar_serialize/numericvar_deserialize: int32
// header fields (unlike numeric_send's int16 — intermediate values may exceed
// the numeric type's ranges), digits unvalidated.
pub fn numericvar_serialize(buf: &mut StringInfo<'_>, var: VarView<'_>) -> PgResult<()> {
    pqformat::pq_sendint32(buf, var.ndigits as u32)?;
    pqformat::pq_sendint32(buf, var.weight as u32)?;
    pqformat::pq_sendint32(buf, var.sign as u32)?;
    pqformat::pq_sendint32(buf, var.dscale as u32)?;
    for &d in var.digits {
        pqformat::pq_sendint16(buf, d as u16)?;
    }
    Ok(())
}

pub fn numericvar_deserialize(buf: &mut StringInfo<'_>, var: &mut NumericVar) -> PgResult<()> {
    let len = pqformat::pq_getmsgint(buf, 4)? as i32;
    var.alloc(len);
    var.weight = pqformat::pq_getmsgint(buf, 4)? as i32;
    var.sign = pqformat::pq_getmsgint(buf, 4)? as u16;
    var.dscale = pqformat::pq_getmsgint(buf, 4)? as i32;
    for slot in var.digits_mut() {
        *slot = pqformat::pq_getmsgint(buf, 2)? as u16 as NumericDigit;
    }
    Ok(())
}

// C numeric.c:5323 numeric_avg_serialize / 5433 numeric_serialize bodies past
// the AggCheckCallContext gate; they differ only in the sumX2 leg.
pub fn numeric_agg_state_serialize(
    state: &mut NumericAggState,
    with_sum_x2: bool,
    buf: &mut StringInfo<'_>,
) -> PgResult<()> {
    let mut tmp = NumericVar::new();
    pqformat::pq_sendint64(buf, state.n as u64)?;
    state.sum_x.finalize(&mut tmp);
    numericvar_serialize(buf, tmp.view())?;
    if with_sum_x2 {
        state.finalize_x2(&mut tmp);
        numericvar_serialize(buf, tmp.view())?;
    }
    pqformat::pq_sendint32(buf, state.max_scale as u32)?;
    pqformat::pq_sendint64(buf, state.max_scale_count as u64)?;
    for count in state.special_counts() {
        pqformat::pq_sendint64(buf, count as u64)?;
    }
    Ok(())
}

// C numeric.c:5375 numeric_avg_deserialize / 5489 numeric_deserialize. C
// allocates with calcSumX2 set for the variant that carries the squares;
// `mcx` is the context the caller stores the state in (digit buffers must
// share it).
pub fn numeric_agg_state_deserialize(
    buf: &mut StringInfo<'_>,
    mcx: Mcx<'_>,
    with_sum_x2: bool,
) -> PgResult<NumericAggState> {
    let mut result = NumericAggState::new(with_sum_x2);
    let mut tmp = NumericVar::new();
    result.n = pqformat::pq_getmsgint64(buf)?;
    numericvar_deserialize(buf, &mut tmp)?;
    result.sum_x.add(mcx, tmp.view())?;
    if with_sum_x2 {
        numericvar_deserialize(buf, &mut tmp)?;
        result.rare_mut(mcx)?.sum_x2.add(mcx, tmp.view())?;
    }
    result.max_scale = pqformat::pq_getmsgint(buf, 4)? as i32;
    result.max_scale_count = pqformat::pq_getmsgint64(buf)?;
    let mut counts = [0i64; 3];
    for count in &mut counts {
        *count = pqformat::pq_getmsgint64(buf)?;
    }
    result.add_special_counts(mcx, counts)?;
    pqformat::pq_getmsgend(buf)?;
    Ok(result)
}

// C numeric.c:5159 numeric_combine / 5251 numeric_avg_combine, non-NULL
// state1 arm. `mcx` is state1's owning agg context.
pub fn numeric_agg_combine(
    state1: &mut NumericAggState,
    state2: &mut NumericAggState,
    mcx: Mcx<'_>,
    with_sum_x2: bool,
) -> PgResult<()> {
    state1.n += state2.n;
    state1.add_special_counts(mcx, state2.special_counts())?;
    if state2.n > 0 {
        if state2.max_scale > state1.max_scale {
            state1.max_scale = state2.max_scale;
            state1.max_scale_count = state2.max_scale_count;
        } else if state2.max_scale == state1.max_scale {
            state1.max_scale_count += state2.max_scale_count;
        }
        state1.sum_x.combine(mcx, &mut state2.sum_x)?;
        if with_sum_x2 {
            let sum_x2 = &mut state2.rare_mut(mcx)?.sum_x2;
            state1.rare_mut(mcx)?.sum_x2.combine(mcx, sum_x2)?;
        }
    }
    Ok(())
}

// C numeric_combine/numeric_avg_combine NULL-state1 arm: field copy into the
// freshly made agg-context state.
pub fn numeric_agg_copy(
    dst: &mut NumericAggState,
    src: &mut NumericAggState,
    mcx: Mcx<'_>,
    with_sum_x2: bool,
) -> PgResult<()> {
    dst.n = src.n;
    dst.add_special_counts(mcx, src.special_counts())?;
    dst.max_scale = src.max_scale;
    dst.max_scale_count = src.max_scale_count;
    dst.sum_x.copy_from(mcx, &mut src.sum_x)?;
    if with_sum_x2 {
        let sum_x2 = &mut src.rare_mut(mcx)?.sum_x2;
        dst.rare_mut(mcx)?.sum_x2.copy_from(mcx, sum_x2)?;
    }
    Ok(())
}

pub fn do_numeric_accum_int64(
    state: &mut NumericAggState,
    mcx: Mcx<'_>,
    newval: i64,
) -> PgResult<()> {
    let img = crate::ops::int64_to_numeric(newval);
    do_numeric_accum(state, mcx, img.num())
}

/// SUM(numeric) final. None = SQL NULL.
pub fn numeric_sum(state: Option<&mut NumericAggState>) -> PgResult<Option<NumericImage>> {
    let Some(state) = state else { return Ok(None) };
    if state.total_count() == 0 {
        return Ok(None);
    }

    let [nan, pinf, ninf] = state.special_counts();
    if nan > 0 || (pinf > 0 && ninf > 0) {
        return Ok(Some(NumericImage::nan()));
    }
    if pinf > 0 {
        return Ok(Some(NumericImage::pinf()));
    }
    if ninf > 0 {
        return Ok(Some(NumericImage::ninf()));
    }

    let mut sum = NumericVar::new();
    state.sum_x.finalize(&mut sum);
    Ok(Some(make_result(sum.view())?))
}

/// AVG(numeric) final. None = SQL NULL.
pub fn numeric_avg(state: Option<&mut NumericAggState>) -> PgResult<Option<NumericImage>> {
    let Some(state) = state else { return Ok(None) };
    if state.total_count() == 0 {
        return Ok(None);
    }

    let [nan, pinf, ninf] = state.special_counts();
    if nan > 0 || (pinf > 0 && ninf > 0) {
        return Ok(Some(NumericImage::nan()));
    }
    if pinf > 0 {
        return Ok(Some(NumericImage::pinf()));
    }
    if ninf > 0 {
        return Ok(Some(NumericImage::ninf()));
    }

    let mut sum = NumericVar::new();
    state.sum_x.finalize(&mut sum);
    let sum_img = make_result(sum.view())?;
    Ok(Some(numeric_avg_div(sum_img.num(), state.n)?))
}

// The arithmetic tail of C numeric_stddev_internal, shared with the poly lane.
fn stddev_from_sums(
    n: i64,
    vsum_x: &NumericVar,
    vsum_x2: NumericVar,
    variance: bool,
    sample: bool,
) -> PgResult<NumericImage> {
    let v_n = int64_to_var(n);
    let one = int64_to_var(1);
    let mut v_nminus1 = NumericVar::new();
    sub_var(v_n.view(), one.view(), &mut v_nminus1);

    let rscale = vsum_x.dscale * 2;

    let mut vsum_x_sq = NumericVar::new();
    mul_var(vsum_x.view(), vsum_x.view(), &mut vsum_x_sq, rscale);
    let mut n_sum_x2 = NumericVar::new();
    mul_var(v_n.view(), vsum_x2.view(), &mut n_sum_x2, rscale);
    let mut numerator = NumericVar::new();
    sub_var(n_sum_x2.view(), vsum_x_sq.view(), &mut numerator);

    let zero = int64_to_var(0);
    if cmp_var(numerator.view(), zero.view()) <= 0 {
        // Roundoff error can produce a negative numerator (C comment).
        return make_result(zero.view());
    }

    let mut denom = NumericVar::new();
    if sample {
        mul_var(v_n.view(), v_nminus1.view(), &mut denom, 0);
    } else {
        mul_var(v_n.view(), v_n.view(), &mut denom, 0);
    }
    let rscale = select_div_scale(numerator.view(), denom.view());
    let mut result = NumericVar::new();
    div_var(
        numerator.view(),
        denom.view(),
        &mut result,
        rscale,
        true,
        true,
    )?;
    if !variance {
        let arg = core::mem::replace(&mut result, NumericVar::new());
        sqrt_var(arg.view(), &mut result, rscale)?;
    }

    make_result(result.view())
}

/// C `numeric_stddev_internal`. None = SQL NULL.
pub fn numeric_stddev_internal(
    state: Option<&mut NumericAggState>,
    variance: bool,
    sample: bool,
) -> PgResult<Option<NumericImage>> {
    let Some(state) = state else { return Ok(None) };
    let tot_count = state.total_count();
    if tot_count == 0 || (sample && tot_count <= 1) {
        return Ok(None);
    }

    // Any NaN or infinity input produces NaN output (C float8 analogy).
    if state.special_counts().iter().any(|&c| c > 0) {
        return Ok(Some(NumericImage::nan()));
    }

    let mut vsum_x = NumericVar::new();
    let mut vsum_x2 = NumericVar::new();
    state.sum_x.finalize(&mut vsum_x);
    state.finalize_x2(&mut vsum_x2);
    Ok(Some(stddev_from_sums(
        state.n, &vsum_x, vsum_x2, variance, sample,
    )?))
}

/// C `numeric_poly_stddev_internal` (HAVE_INT128). None = SQL NULL.
pub fn numeric_poly_stddev_internal(
    state: Option<&Int128AggState>,
    variance: bool,
    sample: bool,
) -> PgResult<Option<NumericImage>> {
    let Some(state) = state else { return Ok(None) };
    if state.n == 0 || (sample && state.n <= 1) {
        return Ok(None);
    }

    let mut vsum_x = NumericVar::new();
    let mut vsum_x2 = NumericVar::new();
    crate::var::int128_to_var(state.sum_x, &mut vsum_x);
    crate::var::int128_to_var(state.sum_x2, &mut vsum_x2);
    Ok(Some(stddev_from_sums(
        state.n, &vsum_x, vsum_x2, variance, sample,
    )?))
}

/// C's Int128AggState (HAVE_INT128 poly aggregate fast path).
#[derive(Default, Clone, Copy)]
pub struct Int128AggState {
    pub calc_sum_x2: bool,
    pub n: i64,
    pub sum_x: i128,
    pub sum_x2: i128,
}

impl Int128AggState {
    pub fn new(calc_sum_x2: bool) -> Int128AggState {
        Int128AggState {
            calc_sum_x2,
            ..Default::default()
        }
    }
}

#[inline]
pub fn do_int128_accum(state: &mut Int128AggState, newval: i128) {
    // C is compiled -fwrapv: overflow wraps silently. wrapping ops keep
    // debug builds identical to release and to C.
    if state.calc_sum_x2 {
        state.sum_x2 = state.sum_x2.wrapping_add(newval.wrapping_mul(newval));
    }
    state.sum_x = state.sum_x.wrapping_add(newval);
    state.n = state.n.wrapping_add(1);
}

#[inline]
pub fn do_int128_discard(state: &mut Int128AggState, newval: i128) {
    // C is compiled -fwrapv: overflow wraps silently (see do_int128_accum).
    if state.calc_sum_x2 {
        state.sum_x2 = state.sum_x2.wrapping_sub(newval.wrapping_mul(newval));
    }
    state.sum_x = state.sum_x.wrapping_sub(newval);
    state.n = state.n.wrapping_sub(1);
}

pub fn numeric_poly_sum(state: Option<&Int128AggState>) -> PgResult<Option<NumericImage>> {
    let Some(state) = state else { return Ok(None) };
    if state.n == 0 {
        return Ok(None);
    }
    let mut result = NumericVar::new();
    crate::var::int128_to_var(state.sum_x, &mut result);
    Ok(Some(make_result(result.view())?))
}

// C numeric.c:5800 numeric_poly_serialize / 5998 int8_avg_serialize,
// HAVE_INT128 arm: int128 sums cross the wire as NumericVar images
// (int128_to_numericvar) so the combine format is platform-independent.
pub fn int128_agg_state_serialize(
    state: &Int128AggState,
    with_sum_x2: bool,
    buf: &mut StringInfo<'_>,
) -> PgResult<()> {
    let mut tmp = NumericVar::new();
    pqformat::pq_sendint64(buf, state.n as u64)?;
    crate::var::int128_to_var(state.sum_x, &mut tmp);
    numericvar_serialize(buf, tmp.view())?;
    if with_sum_x2 {
        crate::var::int128_to_var(state.sum_x2, &mut tmp);
        numericvar_serialize(buf, tmp.view())?;
    }
    Ok(())
}

// C numeric.c:5858 numeric_poly_deserialize / 6047 int8_avg_deserialize.
// C ignores numericvar_to_int128's overflow bool, leaving the palloc0'd sum
// at 0; both variants allocate with calcSumX2=false.
pub fn int128_agg_state_deserialize(
    buf: &mut StringInfo<'_>,
    with_sum_x2: bool,
) -> PgResult<Int128AggState> {
    let mut result = Int128AggState::new(with_sum_x2);
    let mut tmp = NumericVar::new();
    result.n = pqformat::pq_getmsgint64(buf)?;
    numericvar_deserialize(buf, &mut tmp)?;
    result.sum_x = crate::var::var_to_int128(tmp.view()).unwrap_or(0);
    if with_sum_x2 {
        numericvar_deserialize(buf, &mut tmp)?;
        result.sum_x2 = crate::var::var_to_int128(tmp.view()).unwrap_or(0);
    }
    pqformat::pq_getmsgend(buf)?;
    Ok(result)
}

pub fn numeric_poly_avg(state: Option<&Int128AggState>) -> PgResult<Option<NumericImage>> {
    let Some(state) = state else { return Ok(None) };
    if state.n == 0 {
        return Ok(None);
    }
    Ok(Some(crate::ops::int128_avg_div(state.sum_x, state.n)?))
}
