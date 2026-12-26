//! Values that stay in registers (x86-64): what every edge into a block leaves alike is kept behind the merge
//! (`tpde_compiler`'s `entry_regs`), an eviction takes a value the block does not read (`reads_ahead`), and an operand that
//! lies in the frame is read there where nothing reads it again (`in_frame`). Phis handed from block to block share a
//! frame slot (`FnView::pick_phi_slots`), and a value made for one of them is stored there (`FnView::pick_source_slots`).
#![cfg(target_arch = "x86_64")]

use gravity_ir::text::parse_program;
use gravity_ir::*;

/// The reloads in the block `block` of `f`, after its answer over `p[k] = 3^k` was checked.
fn reloads(text: &str, block: u32, want: i64) -> usize {
    events(text, 1, |b| b == Some(block), want)
}

/// The allocator's events of kind `kind` (`REGALLOC_KINDS`) in the blocks `of`, the answer checked.
fn events(text: &str, kind: usize, of: impl Fn(Option<u32>) -> bool, want: i64) -> usize {
    let p = parse_program(text, &|_| None).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let ctx = mcx::MemoryContext::new("entry_regs");
    let c = gravity_tpde::compile_recording(ctx.mcx(), &p).unwrap();
    let cells: Vec<i64> = (0..32).map(|k| 3i64.pow(k)).collect();
    let mut out = 0i64;
    let f: extern "C" fn(*const i64, *mut i64) -> i64 = unsafe { std::mem::transmute(c.entry(Func(0))) };
    assert_eq!(f(cells.as_ptr(), &mut out), want);
    c.regalloc().iter().filter(|e| of(e.block) && gravity_tpde::regalloc_kind(e.event) == kind).count()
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

/// A state of fourteen values, more than there are registers, goes through two nested loops as parameters; the outer loop
/// reads it all, the inner one changes the first: what is only handed on is not stored again on an edge.
#[test]
fn a_state_handed_from_loop_to_loop_keeps_its_slots() {
    const N: usize = 14;
    let list = |x: &str| (0..N).map(|k| format!(" {x}{k}")).collect::<String>();
    let params = |x: &str| (0..N).map(|k| format!(" ({x}{k} i64)")).collect::<String>();
    let sum = |r: &str, x: &str| (1..N).map(|k| format!("({r}{k} (iadd {} {x}{k}))\n", if k == 1 { format!("{x}0") } else { format!("{r}{}", k - 1) })).collect::<String>();
    let mut s = String::from("(program (fn f ((p ptr) (q ptr)) (i64) (block entry ((p ptr) (q ptr)) (z (const i64 0)) (one (const i64 1)) (n (const i64 5))\n");
    for k in 0..N {
        s.push_str(&format!("(a{k} (load i64 p {}))\n", 8 * k));
    }
    s.push_str(&format!("(br outer z z{}))\n", list("a")));
    s.push_str(&format!("(block outer ((i i64) (w i64){})\n{}(w1 (iadd w r{})) (i1 (iadd i one)) (br inner z{}))\n", params("s"), sum("r", "s"), N - 1, list("s")));
    let changed = list("t").replacen(" t0", " t0x", 1);
    s.push_str(&format!("(block inner ((j i64){}) (t0x (iadd t0 one)) (j1 (iadd j one)) (c (icmp slt j1 n)) (condbr c (inner j1{changed}) (last)))\n", params("t")));
    s.push_str(&format!("(block last () (d (icmp slt i1 n)) (condbr d (outer i1 w1{changed}) (end)))\n(block end () (return w1))))\n"));
    // the sum of 3^k at the start of each of the five rounds, 5 more each time
    let want = 5 * (0..N as u32).map(|k| 3i64.pow(k)).sum::<i64>() + 5 * (1 + 2 + 3 + 4);
    // stores on the loops' own edges (the edges from the entry and out are blocks of their own): the counters, the sum and the
    // changed value, not the thirteen others
    let stored = events(&s, 4, |b| b.is_some_and(|b| b != 0), want);
    assert!(stored <= 4, "{stored}");
}

/// Thirty-two values, twice the registers, are made in each of two blocks for the parameters of the next one: a value
/// evicted on the way is stored in its parameter's place, not in one of its own and moved from there.
#[test]
fn a_value_made_for_a_phi_is_stored_in_its_slot() {
    const N: usize = 32;
    let each = |f: &dyn Fn(usize) -> String| (0..N).map(f).collect::<String>();
    let sum = |r: &str, x: &str, w: &str| each(&|k| format!("({r}{k} (iadd {} {x}{k})) ", if k == 0 { w.into() } else { format!("{r}{}", k - 1) }));
    let text = |body: &str| format!("(program (fn f ((p ptr) (q ptr)) (i64) (block entry ((p ptr) (q ptr)) (z (const i64 0)) (one (const i64 1)) (n (const i64 5)) {body}))\n");
    let params = |x: &str| each(&|k| format!(" ({x}{k} i64)"));
    let list = |x: &str| each(&|k| format!(" {x}{k}"));
    let load = |x: &str| each(&|k| format!("({x}{k} (load i64 p {})) ", 8 * k));
    let powers = (0..N as u32).map(|k| 3i64.pow(k)).sum::<i64>();
    let way = |x: &str| format!("(block m{x} () {}(br j{}))", load(x), list(x));
    let s = text(&format!("(h (load i64 p 0)) (c (icmp eq h one)) (condbr c (ma) (mb))) {} {} (block j ({}) {}(return r{}))", way("a"), way("b"), params("s"), sum("r", "s", "z"), N - 1));
    // a parameter that lies in a register takes its value from the frame; there are some forty where no slot is shared
    let loaded = events(&s, 3, |_| true, powers);
    assert!(loaded <= 4, "{loaded}");
    // a round's old state is read behind the new one: by an instruction (`r` adds all of `s`), or by the edge alone (each odd
    // parameter takes the old value whose place the even one before it has)
    let make = |x: &str| each(&|k| format!("({x}{k} (iadd s{k} one)) "));
    let way = |x: &str, first: bool, l: &dyn Fn(usize) -> String| {
        let r = sum(&format!("r{x}"), "s", "w");
        let body = if first { make(x) + &r } else { r + &make(x) };
        format!("(block m{x} () {body}(br g r{x}{}{}))", N - 1, each(l))
    };
    let round = |first: bool, l: &dyn Fn(&str, usize) -> String| {
        text(&format!("{}(br l z z{})) (block l ((i i64) (w i64){}) (i1 (iadd i one)) (o (iand i one)) (c (icmp eq o z)) (condbr c (ma) (mb))) {} {} (block g ((x i64){}) (d (icmp slt i1 n)) (condbr d (l i1 x{}) (e))) (block e () (return x))", load("e"), list("e"), params("s"), way("a", first, &|k| l("a", k)), way("b", first, &|k| l("b", k)), params("u"), list("u")))
    };
    events(&round(true, &|x, k| format!(" {x}{k}")), 3, |_| true, 5 * powers + N as i64 * 10);
    let mut state: Vec<i64> = (0..N as u32).map(|k| 3i64.pow(k)).collect();
    let mut want = 0;
    for _ in 0..5 {
        want += state.iter().sum::<i64>();
        for k in (0..N).step_by(2) {
            (state[k], state[k + 1]) = (state[k] + 1, state[k]);
        }
    }
    events(&round(false, &|x, k| if k % 2 == 0 { format!(" {x}{k}") } else { format!(" s{}", k - 1) }), 3, |_| true, want);
}
