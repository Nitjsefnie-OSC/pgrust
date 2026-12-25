//! What the backends fuse into one instruction (compares into selects, constants and addresses into the instructions that
//! read them), native against the interpreter: every condition, then random programs over a stack slot.

mod common;
use gravity_ir::builder::{FunctionBuilder, ProgramBuilder};
use gravity_ir::text::print_program;
use gravity_ir::*;

const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const CONDS: [IntCond; 10] = [IntCond::Eq, IntCond::Ne, IntCond::Slt, IntCond::Sle, IntCond::Sgt, IntCond::Sge, IntCond::Ult, IntCond::Ule, IntCond::Ugt, IntCond::Uge];
const FCONDS: [FloatCond; 8] = [FloatCond::Eq, FloatCond::Ne, FloatCond::Lt, FloatCond::Le, FloatCond::Gt, FloatCond::Ge, FloatCond::Ordered, FloatCond::Unordered];

fn program(params: &[Type], ret: Type, body: impl Fn(&mut FunctionBuilder<'_>, &[Value]) -> Value) -> Program {
    let mut pb = ProgramBuilder::new();
    let f = pb.declare_func("f", params, &[ret]);
    let mut b = pb.define(f);
    let p = b.params().to_vec();
    let r = body(&mut b, &p);
    b.ret(&[r]);
    pb.finish()
}

fn agree(p: &Program, args: &[u64]) {
    let args: Vec<u64> = args.iter().zip(&p.func(Func(0)).params).map(|(&a, &ty)| gravity_interp::canon(ty, a)).collect();
    let want = gravity_interp::Interp::new(p).run(Func(0), &args).unwrap_or_else(|t| panic!("{t:?} in {}", print_program(p)));
    assert_eq!(common::native(p, Func(0), &args), want, "native against interpreter, args {args:?} of {}", print_program(p));
}

#[test]
fn a_select_takes_every_integer_compare() {
    for ty in INTS {
        for cond in CONDS {
            let other = |b: &mut FunctionBuilder<'_>, p: &[Value], k: Option<i64>| k.map_or(p[1], |k| b.iconst(ty, gravity_interp::canon(ty, k as u64) as i64));
            for k in [None, Some(0), Some(7), Some(-1), Some(i64::MAX)] {
                let programs = [
                    // the values are not the compare's
                    program(&[ty, ty, Type::I64, Type::I64], Type::I64, |b, p| {
                        let y = other(b, p, k);
                        let c = b.icmp(cond, p[0], y);
                        b.select(c, p[2], p[3])
                    }),
                    // the values are the compare's, either way round, twice
                    program(&[ty, ty, Type::I64, Type::I64], ty, |b, p| {
                        let y = other(b, p, k);
                        let c = b.icmp(cond, p[0], y);
                        let (r, s) = (b.select(c, p[0], y), b.select(c, y, p[0]));
                        let r = b.int_bin(IntBinOp::Mul, r, p[1]);
                        b.int_bin(IntBinOp::Sub, r, s)
                    }),
                    // the bool lives on
                    program(&[ty, ty, Type::I64, Type::I64], Type::I64, |b, p| {
                        let y = other(b, p, k);
                        let c = b.icmp(cond, p[0], y);
                        let r = b.select(c, p[2], p[3]);
                        let c = b.conv(ConvOp::Zext, Type::I64, c);
                        b.int_bin(IntBinOp::Add, r, c)
                    }),
                ];
                for x in [0i64, 1, 7, 8, -1, -2, i64::MIN, i64::MAX] {
                    for y in [0i64, 7, -1, i64::MIN] {
                        for p in &programs {
                            agree(p, &[x as u64, y as u64, 0x1111_2222_3333, (-5i64) as u64]);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn a_select_takes_every_float_compare() {
    let values = [0.0f64, -0.0, 1.5, -1.5, f64::INFINITY, f64::NEG_INFINITY, f64::NAN];
    for ty in [Type::F64, Type::F32] {
        for cond in FCONDS {
            let programs = [
                program(&[ty, ty, Type::I64, Type::I64], Type::I64, |b, p| {
                    let c = b.fcmp(cond, p[0], p[1]);
                    b.select(c, p[2], p[3])
                }),
                program(&[ty, ty, Type::I64, Type::I64], ty, |b, p| {
                    let c = b.fcmp(cond, p[0], p[1]);
                    b.select(c, p[0], p[1])
                }),
                program(&[ty, ty, Type::I64, Type::I64], ty, |b, p| {
                    let c = b.fcmp(cond, p[0], p[0]);
                    b.select(c, p[1], p[0])
                }),
            ];
            let raw = |v: f64| if ty == Type::F64 { v.to_bits() } else { (v as f32).to_bits() as u64 };
            for x in values {
                for y in values {
                    for p in &programs {
                        agree(p, &[raw(x), raw(y), 11, 22]);
                    }
                }
            }
        }
    }
}

/// `select c, 1, 0` is a copy of `c`, but not of the double and the float whose bits are 1.
#[test]
fn a_select_of_a_float_with_the_bits_of_one_is_no_bool() {
    for ty in [Type::I64, Type::F64, Type::F32] {
        let p = program(&[Type::I64, Type::I64], ty, |b, p| {
            let c = b.icmp(IntCond::Slt, p[0], p[1]);
            let (one, zero) = (b.const_raw(ty, 1), b.const_raw(ty, 0));
            b.select(c, one, zero)
        });
        agree(&p, &[1, 2]);
        agree(&p, &[2, 1]);
    }
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 16) as usize % n
    }
    fn of<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

const SLOT: i32 = 256;
const TYPES: [Type; 6] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::Bool, Type::F64];

/// The values made so far by type, and the addresses with the least and the most they can be past the slot's start.
struct Live {
    values: Vec<(Type, Value)>,
    at: Vec<(Value, i32, i32)>,
}

fn constant(b: &mut FunctionBuilder<'_>, g: &mut Rng, ty: Type) -> Value {
    match ty {
        Type::F64 => {
            let k = g.of(&[0.0, 1.5, f64::NAN]);
            b.f64const(k)
        }
        Type::Bool => {
            let k = g.below(2) == 1;
            b.bconst(k)
        }
        _ => {
            let k = g.of(&[0i64, 1, -1, 3, 8, 100, 255, 65535, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, -0x8000_0000, -0x8000_0001, 1 << 40]);
            b.iconst(ty, gravity_interp::canon(ty, k as u64) as i64)
        }
    }
}

fn pick(b: &mut FunctionBuilder<'_>, g: &mut Rng, live: &Live, ty: Type) -> Value {
    let of: Vec<Value> = live.values.iter().filter(|x| x.0 == ty).map(|x| x.1).collect();
    // the newest are the likeliest: chains, and values with one use
    match of.len() {
        n if n == 0 || g.below(4) == 0 => constant(b, g, ty),
        n if g.below(2) == 0 => of[n - 1 - g.below(n.min(3))],
        n => of[g.below(n)],
    }
}

fn step(b: &mut FunctionBuilder<'_>, g: &mut Rng, live: &mut Live) {
    let int = g.of(&INTS);
    let (ty, v) = match g.below(16) {
        0..=3 => {
            let (x, y) = (pick(b, g, live, int), pick(b, g, live, int));
            let op = g.of(&[IntBinOp::Add, IntBinOp::Sub, IntBinOp::Mul, IntBinOp::And, IntBinOp::Or, IntBinOp::Xor, IntBinOp::Shl, IntBinOp::Ushr, IntBinOp::Sshr, IntBinOp::Smin, IntBinOp::Umax]);
            (int, b.int_bin(op, x, y))
        }
        4 => {
            let (x, y) = (pick(b, g, live, Type::Bool), pick(b, g, live, Type::Bool));
            let op = g.of(&[IntBinOp::And, IntBinOp::Or, IntBinOp::Xor]);
            (Type::Bool, b.int_bin(op, x, y))
        }
        5 | 6 => {
            let (x, y) = (pick(b, g, live, int), pick(b, g, live, int));
            let cond = g.of(&CONDS);
            (Type::Bool, b.icmp(cond, x, y))
        }
        7 => {
            let (x, y) = (pick(b, g, live, Type::F64), pick(b, g, live, Type::F64));
            let cond = g.of(&FCONDS);
            (Type::Bool, b.fcmp(cond, x, y))
        }
        8 | 9 => {
            let ty = g.of(&TYPES);
            let (c, x, y) = (pick(b, g, live, Type::Bool), pick(b, g, live, ty), pick(b, g, live, ty));
            (ty, b.select(c, x, y))
        }
        10 => {
            let (from, to, op) = g.of(&[
                (Type::I8, Type::I64, ConvOp::Sext), (Type::I32, Type::I64, ConvOp::Zext), (Type::I16, Type::I32, ConvOp::Sext), (Type::Bool, Type::I64, ConvOp::Zext),
                (Type::I64, Type::I32, ConvOp::Trunc), (Type::I64, Type::I8, ConvOp::Trunc), (Type::I32, Type::I16, ConvOp::Trunc),
                (Type::I64, Type::F64, ConvOp::Bitcast), (Type::F64, Type::I64, ConvOp::Bitcast),
            ]);
            let x = pick(b, g, live, from);
            (to, b.conv(op, to, x))
        }
        11 | 12 => {
            // an address further on: by a constant, or by an index masked to stay in the slot
            let (base, least, most) = g.of(&live.at);
            let scale = g.of(&[1u8, 2, 3, 4, 8, 0]);
            let back = g.below(least as usize + 1) as i32;
            let (index, from, to) = if g.below(2) == 0 {
                let k = g.below(4) as i64;
                (b.iconst(Type::I64, k), k as i32, k as i32)
            } else {
                let x = pick(b, g, live, Type::I64);
                let mask = b.iconst(Type::I64, 3);
                (b.int_bin(IntBinOp::And, x, mask), 0, 3)
            };
            let (least, most) = (least + from * i32::from(scale) - back, most + to * i32::from(scale) - back);
            if most <= SLOT - 8 {
                live.at.push((b.ptr_add(base, index, scale, -back), least, most));
            }
            return;
        }
        13 => {
            let ty = g.of(&TYPES);
            let (at, _, most) = g.of(&live.at);
            let offset = g.below((SLOT - 8 - most) as usize + 1) as i32;
            // a Bool is loaded only where one was stored: compare a byte instead
            if ty == Type::Bool {
                let x = b.load_unaligned(Type::I8, at, offset);
                let zero = b.iconst(Type::I8, 0);
                (Type::Bool, b.icmp(IntCond::Ne, x, zero))
            } else if ty.is_int() && ty != Type::I64 && g.below(2) == 0 {
                (Type::I64, b.load_zext_unaligned(ty, at, offset))
            } else {
                (ty, b.load_unaligned(ty, at, offset))
            }
        }
        _ => {
            let ty = g.of(&TYPES);
            let (at, _, most) = g.of(&live.at);
            let offset = g.below((SLOT - 8 - most) as usize + 1) as i32;
            let v = pick(b, g, live, ty);
            b.store_unaligned(at, offset, v);
            return;
        }
    };
    live.values.push((ty, v));
}

/// `f(i64, i64, f64)`: random steps over 256 bytes of stack and a two-armed branch in their middle; the result mixes the
/// slot and every value made in the blocks that dominate the end.
fn random_program(seed: u64) -> Program {
    let mut g = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut pb = ProgramBuilder::new();
    let f = pb.declare_func("f", &[Type::I64, Type::I64, Type::F64], &[Type::I64]);
    let mut b = pb.define(f);
    let p = b.params().to_vec();
    let slot = b.declare_stack_slot(SLOT as u32, 16);
    let base = b.stack_addr(slot);
    for i in 0..SLOT / 8 {
        b.store(base, i * 8, p[(i % 2) as usize]);
    }
    let mut live = Live { values: vec![(Type::I64, p[0]), (Type::I64, p[1]), (Type::F64, p[2])], at: vec![(base, 0, 0)] };
    for _ in 0..g.below(24) + 4 {
        step(&mut b, &mut g, &mut live);
    }
    let blocks = [b.create_block(&[]), b.create_block(&[])];
    let end = b.create_block(&[Type::I64]);
    let c = pick(&mut b, &mut g, &live, Type::Bool);
    b.cond_br(c, (blocks[0], &[]), (blocks[1], &[]));
    for block in blocks {
        b.switch_to(block);
        let (values, at) = (live.values.len(), live.at.len());
        for _ in 0..g.below(12) {
            step(&mut b, &mut g, &mut live);
        }
        let v = pick(&mut b, &mut g, &live, Type::I64);
        b.br(end, &[v]);
        live.values.truncate(values);
        live.at.truncate(at);
    }
    b.switch_to(end);
    live.values.push((Type::I64, b.block_params(end)[0]));
    for _ in 0..g.below(12) {
        step(&mut b, &mut g, &mut live);
    }
    let mut sum = b.iconst(Type::I64, 1);
    let words = (0..SLOT / 8).map(|i| b.load(Type::I64, base, i * 8)).collect::<Vec<_>>();
    // most values die unread, so that what one use fuses is not kept by the sum
    let made = live.values.iter().filter(|_| g.below(4) == 0).copied().collect::<Vec<_>>();
    let made = made.into_iter().filter(|x| x.0 != Type::F64).map(|(ty, v)| if ty == Type::I64 { v } else { b.conv(ConvOp::Sext, Type::I64, v) }).collect::<Vec<_>>();
    for v in words.into_iter().chain(made) {
        let k = b.iconst(Type::I64, 0x100_0193);
        sum = b.int_bin(IntBinOp::Mul, sum, k);
        sum = b.int_bin(IntBinOp::Xor, sum, v);
    }
    b.ret(&[sum]);
    pb.finish()
}

/// `GRAVITY_FUSED_FUZZ_N` programs (default 3,000), each on four argument sets.
#[test]
fn random_programs_agree() {
    let n = std::env::var("GRAVITY_FUSED_FUZZ_N").ok().and_then(|n| n.parse().ok()).unwrap_or(3_000u64);
    let from = std::env::var("GRAVITY_FUSED_FUZZ_FROM").ok().and_then(|n| n.parse().ok()).unwrap_or(0u64);
    let mut bad = Vec::new();
    for seed in from..from + n {
        let p = random_program(seed);
        gravity_ir::verify::verify(&p).unwrap_or_else(|e| panic!("seed {seed}: {e:?}\n{}", print_program(&p)));
        for args in [[0, 0, 0], [5, (-3i64) as u64, 1.5f64.to_bits()], [u64::MAX, 1 << 31, f64::NAN.to_bits()], [0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, (-0.0f64).to_bits()]] {
            if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| agree(&p, &args))).is_err() {
                bad.push(seed);
                if bad.len() == 1 {
                    eprintln!("seed {seed} args {args:?}\n{}", print_program(&p));
                }
                break;
            }
        }
    }
    assert!(bad.is_empty(), "{} of {n} programs differ: {:?}", bad.len(), &bad[..bad.len().min(20)]);
}
