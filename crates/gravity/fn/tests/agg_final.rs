//! gravity_fn's aggregate finals (agg_final.rs) at their edges.
use gravity_fn::agg_final::{num_avg, num_sum, SENT_HI};
use gravity_fn::{ErrSlot, Region, Ret, ERROR};

/// D299: a numeric sum past the packed sum's range (the OVERFLOW code, 4) raises 22003 from sum and avg; it printed
/// `-Infinity` before (every code past NaN / Infinity rendered as -Infinity).
#[test]
fn d299_an_overflowed_sum_raises() {
    let finals: [fn(*mut ErrSlot, *mut Region) -> Ret; 2] = [|e, r| num_sum(e, r, 4, SENT_HI, 2), |e, r| num_avg(e, r, 4, SENT_HI, 3, 2)];
    for ret in finals {
        let (mut e, mut bytes) = (ErrSlot::NONE, [0u8; 64]);
        let mut r = Region::over(&mut bytes);
        assert_eq!(ret(&mut e, &mut r).status, ERROR);
        let err = e.take().expect("the error");
        assert_eq!(err.sqlstate(), types_error::ERRCODE_NUMERIC_VALUE_OUT_OF_RANGE);
    }
}

/// The image a final wrote (its `Ret` points at a 4-byte-header varlena in the region).
fn image(ret: Ret) -> Vec<u8> {
    assert_eq!(ret.status, gravity_fn::OK);
    let p = ret.val as usize as *const u8;
    // SAFETY: an OK numeric final returns a live 4-byte-header varlena.
    unsafe { core::slice::from_raw_parts(p, (p.cast::<u32>().read_unaligned() >> 2) as usize).to_vec() }
}

fn pg(text: &str) -> Vec<u8> {
    adt_numeric::numeric_in(text, -1, None).unwrap().unwrap().as_bytes().to_vec()
}

fn wide(v: i128, top: i64) -> [u64; 4] {
    [v as u64, (v >> 64) as u64, top as u64, (top >> 63) as u64]
}

/// V4R-38: an i256 sum renders as PostgreSQL's numeric at its scale (every digit, the dscale kept, a sign, zero), past
/// i128 too; avg divides as numeric_avg (20 digits of 1.000000 / 3; a 33-digit quotient rounded half away at dscale 6); the OVERFLOW code raises 22003, a NaN sum is NaN.
#[test]
fn v4r38_i256_finals_are_pg_numerics() {
    use gravity_fn::agg_final::{num_avg256, num_sum256, SP_NAN, SP_OVERFLOW};
    let sum = |w: [u64; 4], scale: i64| {
        let (mut e, mut bytes) = (ErrSlot::NONE, [0u8; 128]);
        let mut r = Region::over(&mut bytes);
        let ret = unsafe { num_sum256(&mut e, &mut r, w.as_ptr(), scale) };
        (ret.status == gravity_fn::OK).then(|| image(ret)).ok_or_else(|| e.take().expect("the error"))
    };
    let avg = |w: [u64; 4], n: i64, scale: i64| {
        let (mut e, mut bytes) = (ErrSlot::NONE, [0u8; 128]);
        let mut r = Region::over(&mut bytes);
        let ret = unsafe { num_avg256(&mut e, &mut r, w.as_ptr(), n, scale) };
        (ret.status == gravity_fn::OK).then(|| image(ret)).ok_or_else(|| e.take().expect("the error"))
    };
    assert_eq!(sum(wide(12_345_678_900, 0), 6).unwrap(), pg("12345.678900"));
    assert_eq!(sum(wide(-7_250_000, -1), 6).unwrap(), pg("-7.250000"));
    assert_eq!(sum(wide(0, 0), 6).unwrap(), pg("0.000000"));
    assert_eq!(sum(wide(5, 0), 0).unwrap(), pg("5"));
    // 2^128 + 1 at scale 6: past i128's words
    assert_eq!(sum([1, 0, 1, 0], 6).unwrap(), pg("340282366920938463463374607431768.211457"));
    assert_eq!(sum([u64::MAX, u64::MAX, u64::MAX - 1, u64::MAX], 2).unwrap(), pg("-3402823669209384634633746074317682114.57"));
    assert_eq!(avg(wide(1_000_000, 0), 3, 6).unwrap(), pg("0.33333333333333333333"));
    assert_eq!(avg([1, 0, 1, 0], 2, 6).unwrap(), pg("170141183460469231731687303715884.105729"));
    assert_eq!(sum([SP_NAN as u64, 0, 0, SENT_HI as u64], 6).unwrap(), pg("NaN"));
    for err in [sum([SP_OVERFLOW as u64, 0, 0, SENT_HI as u64], 6).unwrap_err(), avg([SP_OVERFLOW as u64, 0, 0, SENT_HI as u64], 4, 6).unwrap_err()] {
        assert_eq!(err.sqlstate(), types_error::ERRCODE_NUMERIC_VALUE_OUT_OF_RANGE);
    }
}

/// The i256 `w` as decimal text with `scale` digits after the point (`-12.345000`).
fn wide_text(w: [u64; 4], scale: usize) -> String {
    let (mut m, neg) = gravity_fn::agg_final::wide_abs(w);
    let mut digits = Vec::with_capacity(80);
    while m != [0; 4] || digits.len() <= scale {
        digits.push(b'0' + gravity_fn::agg_final::wide_divrem(&mut m, 10) as u8);
    }
    let mut s = String::with_capacity(digits.len() + 2);
    if neg {
        s.push('-');
    }
    for (i, d) in digits.iter().rev().enumerate() {
        if scale > 0 && i == digits.len() - scale {
            s.push('.');
        }
        s.push(*d as char);
    }
    s
}

/// An i256 sum's image is the one `numeric_in` reads from its digits: every length of value, scale and run of zeros.
#[test]
fn wide_sums_are_the_numerics_of_their_text() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for round in 0..20_000 {
        let (bits, scale) = (next() % 255, (next() % 45) as i64);
        let mut m = [next(), next(), next(), next() >> 1];
        for (i, w) in m.iter_mut().enumerate() {
            let keep = (bits + 1).saturating_sub(64 * i as u64).min(64);
            *w &= if keep == 0 { 0 } else { u64::MAX >> (64 - keep) };
        }
        if round % 3 == 0 {
            // a run of zeros at the end
            let p = 10u64.pow((next() % 20) as u32);
            gravity_fn::agg_final::wide_divrem(&mut m, p);
            assert!(gravity_fn::agg_final::wide_mul_add(&mut m, p, 0));
        }
        let mut w = m;
        if round % 2 == 1 {
            // the two's complement: every bit past the lowest one set turned
            w = m.map(|v| !v);
            let _ = w.iter_mut().try_for_each(|v| { *v = v.wrapping_add(1); if *v == 0 { Ok(()) } else { Err(()) } });
        }
        let (mut e, mut bytes) = (ErrSlot::NONE, [0u8; 128]);
        let mut r = Region::over(&mut bytes);
        let ret = unsafe { gravity_fn::agg_final::num_sum256(&mut e, &mut r, w.as_ptr(), scale) };
        assert_eq!(image(ret), pg(&wide_text(w, scale as usize)), "{w:?} at {scale}");
    }
}

/// D4567: a sum of quotients exact at its register's scale prints at the largest select_div_scale display scale its rows
/// had (617.28 at 3 places shown at 16, a zero at 20), its avg divides that image as numeric_avg; a NaN sum is NaN, an
/// empty avg NULL. A quotient's image reads back at the register's scale while every digit past it is zero.
#[test]
fn d4567_padded_finals_are_pg_numerics() {
    use gravity_fn::agg_final::{num_avg_pad, num_mantissa_within, num_sum_pad, MANT_NAN, NO_MANTISSA, SP_NAN};
    let sum = |m: i128, scale: i64, d: i64| {
        let (mut e, mut bytes) = (ErrSlot::NONE, [0u8; 128]);
        let mut r = Region::over(&mut bytes);
        image(num_sum_pad(&mut e, &mut r, m as i64, (m >> 64) as i64, scale, d))
    };
    let avg = |m: i128, n: i64, scale: i64, d: i64| {
        let (mut e, mut bytes) = (ErrSlot::NONE, [0u8; 128]);
        let mut r = Region::over(&mut bytes);
        let ret = num_avg_pad(&mut e, &mut r, m as i64, (m >> 64) as i64, n, scale, d);
        (ret.status == gravity_fn::OK && ret.val != 0).then(|| image(ret))
    };
    assert_eq!(sum(617_280, 3, 16), pg("617.2800000000000000"));
    assert_eq!(sum(-617_285, 3, 16), pg("-617.2850000000000000"));
    assert_eq!(sum(0, 3, 20), pg("0.00000000000000000000"));
    assert_eq!(sum(5, 3, 24), pg("0.005000000000000000000000"));
    assert_eq!(sum(i64::MAX as i128 * 1000, 12, 16), pg("9223372036.8547758070000000"));
    assert_eq!(sum(SP_NAN as i128 | ((SENT_HI as i128) << 64), 3, 16), pg("NaN"));
    assert_eq!(avg(1_234_560, 3, 3, 16), Some(pg("411.5200000000000000")));
    assert_eq!(avg(1_000, 3, 3, 20), Some(pg("0.33333333333333333333")));
    assert_eq!(avg(0, 0, 3, 16), None);
    let within = |t: &str, scale: i64| unsafe { num_mantissa_within(pg(t).as_ptr(), scale) };
    assert_eq!(within("617.2800000000000000", 3), 617_280);
    assert_eq!(within("-0.0050000000000000000000", 3), -5);
    assert_eq!(within("0.00000000000000000000", 3), 0);
    assert_eq!(within("617.2810000000000000", 2), NO_MANTISSA);
    assert_eq!(within("617.28", 2), 61_728);
    assert_eq!(within("617.28", 3), NO_MANTISSA);
    assert_eq!(within("NaN", 3), MANT_NAN);
}

/// A `NumDyn` state is PostgreSQL's sum and average: random values of 0 to 25 decimals up to 10^18, sums past the range,
/// NaN and the infinities, some times an integer, folded in one to four states merged in any order.
#[test]
fn num_dyn_is_pg_s_sum_and_average() {
    use gravity_abi::breaker::NumDyn;
    use gravity_fn::agg_final::{num_dyn_image, num_dyn_short, num_dyn_step, num_dyn_step_times};
    let mut short = 0;
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    let alloc = |n: usize| vec![0u64; n.div_ceil(8)].leak().as_mut_ptr().cast::<u8>();
    for round in 0..6_000 {
        let (wide, top) = (next(4) == 0, [2, 6, 11, 18][next(4) as usize]);
        let parts = 1 + next(4) as usize;
        let mut states = vec![NumDyn::default(); parts];
        let (mut sum, rows) = (pg("0"), 1 + next(12));
        for _ in 0..rows {
            let text = match next(400) {
                0 => "NaN".to_string(),
                1 => "Infinity".to_string(),
                2 => "-Infinity".to_string(),
                _ => {
                    let scale = next(if wide { 26 } else { 11 }) as usize;
                    let digits = 1 + next(top) as u32;
                    let whole = next(10u64.pow(digits));
                    let part: String = (0..scale).map(|_| char::from(b'0' + if next(3) == 0 { 0 } else { next(10) as u8 })).collect();
                    format!("{}{whole}{}{part}", if next(2) == 0 { "-" } else { "" }, if scale == 0 { "" } else { "." })
                }
            };
            let v = pg(&text);
            // the payload at an odd address, as behind a 1-byte header
            let mut odd = vec![0u8; 1];
            odd.extend_from_slice(&v[4..]);
            let s = &mut states[next(parts as u64) as usize];
            // every other row a product with an integer, small ones and the largest
            let term = if next(2) == 0 {
                assert!(unsafe { num_dyn_step(s, &odd[1..], alloc) }.unwrap());
                v
            } else {
                let m = next(1 << 63) as i64 >> next(63);
                let m = [m, -m, i64::MIN][next(100) as usize % 2 + (next(200) == 0) as usize];
                assert!(unsafe { num_dyn_step_times(s, &odd[1..], m, alloc) }.unwrap());
                adt_numeric::numeric_mul_common(num(&v), adt_numeric::int64_to_numeric(m).num()).unwrap().as_bytes().to_vec()
            };
            sum = adt_numeric::numeric_add_common(num(&sum), num(&term)).unwrap().as_bytes().to_vec();
        }
        while states.len() > 1 {
            let from = states.swap_remove(next(states.len() as u64) as usize);
            let into = next(states.len() as u64) as usize;
            states[into].merge(&from);
        }
        let s = &states[0];
        assert_eq!(s.n, rows);
        assert_eq!(unsafe { num_dyn_image(s, false) }.unwrap().as_bytes(), sum, "round {round}");
        if let Some(img) = num_dyn_short(s) {
            assert_eq!(img.as_bytes(), sum, "round {round}: in place");
            short += 1;
        }
        assert_eq!(unsafe { num_dyn_image(s, true) }.unwrap().as_bytes(), adt_numeric::numeric_avg_div(num(&sum), rows as i64).unwrap().as_bytes(), "round {round}: avg");
    }
    assert!(short > 500, "{short} sums in place");
}

fn num(image: &[u8]) -> adt_numeric::Num<'_> {
    adt_numeric::Num::from_payload(&image[4..])
}
