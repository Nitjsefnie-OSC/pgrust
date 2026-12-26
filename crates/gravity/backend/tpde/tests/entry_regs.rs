//! Values that stay in registers (x86-64): what every edge into a block leaves alike is kept behind the merge
//! (`tpde_compiler`'s `entry_regs`), an eviction takes a value the block does not read (`reads_ahead`), and an operand that
//! lies in the frame is read there where nothing reads it again (`in_frame`).
#![cfg(target_arch = "x86_64")]

use gravity_ir::text::parse_program;
use gravity_ir::*;

/// The reloads in the block `block` of `f`, after its answer over `p[k] = 3^k` was checked.
fn reloads(text: &str, block: u32, want: i64) -> usize {
    let p = parse_program(text, &|_| None).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let ctx = mcx::MemoryContext::new("entry_regs");
    let c = gravity_tpde::compile_recording(ctx.mcx(), &p).unwrap();
    let cells: Vec<i64> = (0..32).map(|k| 3i64.pow(k)).collect();
    let mut out = 0i64;
    let f: extern "C" fn(*const i64, *mut i64) -> i64 = unsafe { std::mem::transmute(c.entry(Func(0))) };
    assert_eq!(f(cells.as_ptr(), &mut out), want);
    c.regalloc().iter().filter(|e| e.block == Some(block) && gravity_tpde::regalloc_kind(e.event) == 1).count()
}

#[test]
fn a_merge_keeps_what_both_arms_leave() {
    const N: usize = 8;
    let mut s = String::from("(program (fn f ((p ptr) (q ptr)) (i64) (block entry ((p ptr) (q ptr))\n");
    for k in 0..N {
        s.push_str(&format!("(a{k} (load i64 p {}))\n", 8 * k));
    }
    s.push_str("(one (const i64 1)) (w (icmp slt a0 a1)) (condbr w (left) (right)))\n");
    s.push_str("(block left () ((store q 0 one)) (br join))\n(block right () ((store q 0 a0)) (br join))\n(block join () (s0 (iadd a0 a0))\n");
    for k in 1..N {
        s.push_str(&format!("(s{k} (iadd s{} a{k}))\n", k - 1));
    }
    s.push_str(&format!("(return s{}))))\n", N - 1));
    assert_eq!(reloads(&s, 3, 1 + (0..N as u32).map(|k| 3i64.pow(k)).sum::<i64>()), 0);
}

/// Seven values read in the next block (1) alone, seven read in this one (0), more than there are registers; the answer.
fn far_and_near() -> (String, i64) {
    const N: usize = 7;
    let mut s = String::from("(program (fn f ((p ptr) (q ptr)) (i64) (block entry ((p ptr) (q ptr))\n");
    for k in 0..N {
        s.push_str(&format!("(far{k} (load i64 p {}))\n", 8 * k));
    }
    for k in 0..N {
        s.push_str(&format!("(near{k} (load i64 p {}))\n", 8 * (N + k)));
    }
    s.push_str("(n0 (iadd near0 near0))\n");
    for k in 1..N {
        s.push_str(&format!("(n{k} (iadd n{} near{k}))\n", k - 1));
    }
    s.push_str(&format!("((store q 0 n{}))\n(br next))\n(block next ()\n(f0 (iadd far0 n{}))\n", N - 1, N - 1));
    for k in 1..N {
        s.push_str(&format!("(f{k} (iadd f{} far{k}))\n", k - 1));
    }
    s.push_str(&format!("(return f{}))))\n", N - 1));
    let want = (0..2 * N as u32).map(|k| 3i64.pow(k)).sum::<i64>() + 3i64.pow(N as u32);
    (s, want)
}

#[test]
fn an_eviction_spares_what_the_block_reads_next() {
    let (text, want) = far_and_near();
    assert_eq!(reloads(&text, 0, want), 0);
}

#[test]
fn a_value_read_once_more_is_read_in_the_frame() {
    let (text, want) = far_and_near();
    assert_eq!(reloads(&text, 1, want), 0);
}

/// `and` sets the flags its branch asks for: no `test r, r` behind it.
#[test]
fn a_branch_uses_the_flags_of_the_and_before_it() {
    let text = "(program (fn f ((a i64) (b i64)) (i64) (block entry ((a i64) (b i64)) (z (const i64 0)) (x (iand a b)) (c (icmp ne x z)) (condbr c (yes) (no)))\n(block yes () (return x)) (block no () (return b))))";
    let p = parse_program(text, &|_| None).unwrap_or_else(|e| panic!("{e}"));
    let ctx = mcx::MemoryContext::new("entry_regs");
    let c = gravity_tpde::compile(ctx.mcx(), &p).unwrap();
    let f: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(c.entry(Func(0))) };
    assert_eq!((f(6, 3), f(4, 3)), (2, 3));
    let code = unsafe { std::slice::from_raw_parts(c.entry(Func(0)) as *const u8, c.size(Func(0))) };
    assert!(!code.windows(2).any(|w| (0x48..0x50).contains(&w[0]) && w[1] == 0x85), "{code:x?}");
}
