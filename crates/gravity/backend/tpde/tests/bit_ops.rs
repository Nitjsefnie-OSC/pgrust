//! Bit work of x86-64 programs in few instructions: a variable shift needs no `cl` (BMI2), one bit of a word is a flag
//! as it stands, and a mask of a masked or widened value is one mask.
#![cfg(target_arch = "x86_64")]

use gravity_ir::text::parse_program;
use gravity_ir::*;

/// `f(p) -> i64` with the i64 cells `p`: its answer and its code.
fn run(body: &str, cells: &[i64]) -> (i64, Vec<u8>) {
    let text = format!("(program (fn f ((p ptr)) (i64) (block entry ((p ptr)) {body})))");
    let p = parse_program(&text, &|_| None).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let ctx = mcx::MemoryContext::new("bit_ops");
    let c = gravity_tpde::compile(ctx.mcx(), &p).unwrap();
    let f: extern "C" fn(*const i64) -> i64 = unsafe { std::mem::transmute(c.entry(Func(0))) };
    (f(cells.as_ptr()), unsafe { std::slice::from_raw_parts(c.entry(Func(0)) as *const u8, c.size(Func(0))) }.to_vec())
}

/// `setcc` stands in the code.
fn sets(code: &[u8]) -> bool {
    code.windows(2).any(|w| w[0] == 0x0f && (0x90..0xa0).contains(&w[1]))
}

#[test]
fn a_variable_shift_takes_its_count_from_any_register() {
    let x = 0x8123_4567_89ab_cdefu64 as i64;
    for n in [0i64, 1, 31, 32, 63, 64, 65] {
        let m = n as u32;
        for (op, wide, narrow) in [("shl", x.wrapping_shl(m), (x as i32).wrapping_shl(m)), ("ushr", (x as u64).wrapping_shr(m) as i64, (x as u32).wrapping_shr(m) as i32), ("sshr", x.wrapping_shr(m), (x as i32).wrapping_shr(m))] {
            let (got, code) = run(&format!("(x (load i64 p 0)) (n (load i64 p 8)) (r ({op} x n)) (s (iadd r x)) (t (isub s x)) (return t)"), &[x, n]);
            assert_eq!(got, wide, "{op} {n}");
            if std::is_x86_feature_detected!("bmi2") {
                assert!(!code.windows(2).any(|w| w[0] == 0xd3 && w[1] >= 0xe0), "a shift by cl: {code:x?}");
            }
            let (got, _) = run(&format!("(x (load i32 p 0)) (n (load i32 p 8)) (r ({op} x n)) (s (sext i64 r)) (return s)"), &[x, n]);
            assert_eq!(got, narrow as i64, "{op} i32 {n}");
        }
    }
}

#[test]
fn one_bit_of_a_word_is_a_flag_as_it_stands() {
    for x in [0i64, 1, 2, 3, -1] {
        let (got, code) = run("(x (load i64 p 0)) (one (const i64 1)) (z (const i64 0)) (b (iand x one)) (c (icmp ne b z)) (w (zext i64 c)) (r (iadd w x)) (return r)", &[x]);
        assert_eq!(got, (x & 1) + x);
        assert!(!sets(&code), "{code:x?}");
    }
}

#[test]
fn a_mask_of_a_mask_is_one_mask() {
    let (x, wide) = (0x1234_5678_9abc_def7i64, "(m (const i64 4294967295)) (k (const i64 15))");
    let len = |body: &str, want: i64| {
        let (got, code) = run(body, &[x]);
        assert_eq!(got, want);
        code.len()
    };
    let plain = len("(x (load i64 p 0)) (k (const i64 15)) (r (iand x k)) (return r)", 7);
    assert_eq!(len(&format!("(x (load i64 p 0)) {wide} (y (iand x m)) (r (iand y k)) (return r)"), 7), plain);
    // the outer mask asks for bits the inner one clears: both stay
    assert!(len("(x (load i64 p 0)) (m (const i64 5)) (k (const i64 15)) (y (iand x m)) (r (iand y k)) (return r)", 5) > plain);
    // a value read elsewhere too keeps its mask
    assert_eq!(run(&format!("(x (load i64 p 0)) {wide} (y (iand x m)) (r (iand y k)) (s (iadd y r)) (return s)"), &[x]).0, (x & 0xffff_ffff) + 7);
    assert_eq!(run("(x (load i32 p 0)) (k (const i64 255)) (y (zext i64 x)) (r (iand y k)) (return r)", &[-2]).0, 254);
}

#[test]
fn two_choices_by_one_flag_test_it_once() {
    for c in [0i64, 1] {
        let (got, code) = run("(x (load i64 p 0)) (z (const i64 0)) (a (load i64 p 8)) (b (load i64 p 16)) (d (load i64 p 24)) (e (load i64 p 32)) (c (icmp ne x z)) (r (select c a b)) (s (select c d e)) (t (isub r s)) (u (zext i64 c)) (v (iadd t u)) (return v)", &[c, 10, 20, 300, 4000]);
        assert_eq!(got, if c == 1 { 10 - 300 + 1 } else { 20 - 4000 });
        // `test r64, r64`: REX.W 85 with a register form
        let tests = code.windows(3).filter(|w| (0x48..0x50).contains(&w[0]) && w[1] == 0x85 && w[2] >= 0xc0).count();
        assert!(tests <= 2, "{tests}: {code:x?}");
    }
}
