//! Road `agg.num_side` (decompose agg `cell`): sum / avg over numerics with no declared scale, folded in the group's record
//! (abi `NumDyn` in a `SumNumDyn` / `AvgNumDyn` slot), where class.num_varlena's hosted state would be the aggregate
//! arena's: records spill, merge and leave the table as any other's. The sum is an i128 at scale 20; a value with more
//! decimals or of 10^12 and more is kept beside it as a numeric (`NumNode`), exactly. A row's add, a merge and the final
//! are one host call each (raw.rs `dynsum`). A row steps into its record alone (`record_only`): a carry would merge at
//! every key change. Dispatched by slot kind from class.num_varlena (`of`). Owner M1-FOLD.
use gravity_abi::breaker::SlotKind;
use gravity_decompose::ops::shared::agg::AggDecl;
use gravity_decompose::ops::shared::agg_class::Trans;
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{Block, ConvOp, HostFlags, IntBinOp, IntCond, Type, Value};
use gravity_decompose::catalog::numeric::F_NUMERIC_MUL;
use types_core::{INT4OID, INT8OID};
use types_nodes::Node;

use crate::admit::refusal::Reason;
use crate::face::fold::{Acc, AccShape, FoldClass};
use crate::frame::env::Env;
use crate::ops::agg::numeric::raw::dynsum::{num_dyn_final, num_dyn_merge, num_dyn_row, num_dyn_times};
use crate::ops::Table;
use crate::rep::CellRef;

crate::strategies! {
    /// sum / avg over a numeric without a declared scale in a hashed group's records (this file; decompose reads the road,
    /// on by default: named off plainly, the call folds the hosted state).
    NUM_SIDE = 167, "agg.num_side", NumAny;
}

pub(crate) const ROWS: Table = Table { strategies: &[(NUM_SIDE, &())], ..crate::ops::NONE };

pub(crate) struct NumDynSum;
pub(crate) static SUM: NumDynSum = NumDynSum;

/// The class of `a` where decompose gave it such a slot.
pub(crate) fn of(a: &AggDecl<'_>) -> Option<&'static dyn FoldClass> {
    matches!(a.trans, Trans::Abi(SlotKind::SumNumDyn | SlotKind::AvgNumDyn)).then_some(&SUM as &dyn FoldClass)
}

/// `a`'s argument `x * y::numeric` with `y` an int4 or int8 as `[x, y]`, its step's two arguments (`step_with`): the product is
/// made in the state, not as a numeric. Both are read on every row, and a NULL of either is the product's, as the operator's.
pub(crate) fn factors<'p>(a: &AggDecl<'p>) -> Option<[Node<'p>; 2]> {
    of(a)?;
    let r = a.node.as_aggref().filter(|r| r.args.len() == 1)?;
    let e = r.args.iter().next().map(|t| t.as_target_entry().map_or(t, |t| t.expr))?;
    let o = e.as_op_expr().filter(|o| o.opfuncid == F_NUMERIC_MUL && o.args.len() == 2)?;
    let (x, y) = (o.args.nth(0), o.args.nth(1));
    let int = |e: Node<'p>| {
        let f = e.as_func_expr().filter(|f| f.args.len() == 1 && matches!(types_core::cast::exact_to_numeric(f.funcid), Some(INT4OID | INT8OID)))?;
        Some(f.args.nth(0))
    };
    int(y).map(|y| [x, y]).or_else(|| int(x).map(|x| [y, x]))
}

/// The state's words, a sum's count its validity.
const WORDS: usize = 4;

fn avg(a: &AggDecl<'_>) -> bool {
    matches!(a.trans, Trans::Abi(SlotKind::AvgNumDyn))
}

pub(crate) fn load(b: &mut FunctionBuilder<'_>, env: &Env, a: &AggDecl<'_>, acc: &Acc<'_>) -> [Value; WORDS] {
    match acc {
        Acc::Regs(r) => [r[0], r[1], r[2], r[3]],
        Acc::Slot { base, off, valid } => {
            let ok = crate::ops::shared::slots::slot_ok(b, env, *base, *valid);
            let mut w = [env.zero; WORDS];
            for (k, v) in w.iter_mut().enumerate().take(if avg(a) { 4 } else { 3 }) {
                let x = b.load(Type::I64, *base, off + 8 * k as i32);
                *v = b.select(ok, x, env.zero);
            }
            if !avg(a) {
                w[3] = b.conv(gravity_ir::ConvOp::Zext, Type::I64, ok);
            }
            w
        }
    }
}

fn store(b: &mut FunctionBuilder<'_>, env: &Env, a: &AggDecl<'_>, acc: Acc<'_>, w: [Value; WORDS]) {
    match acc {
        Acc::Regs(r) => r[..WORDS].copy_from_slice(&w),
        Acc::Slot { base, off, valid } => {
            for (k, &v) in w.iter().enumerate().take(if avg(a) { 4 } else { 3 }) {
                b.store(base, off + 8 * k as i32, v);
            }
            let any = b.icmp(IntCond::Ne, w[3], env.zero);
            crate::ops::shared::slots::mark(b, env, base, valid, any);
        }
    }
}

/// `w` in memory: the address of its words.
fn spill(b: &mut FunctionBuilder<'_>, w: &[Value; WORDS]) -> Value {
    let s = b.declare_stack_slot(8 * WORDS as u32, 8);
    let p = b.stack_addr(s);
    w.iter().enumerate().for_each(|(k, &v)| b.store(p, 8 * k as i32, v));
    p
}

fn reload(b: &mut FunctionBuilder<'_>, p: Value) -> [Value; WORDS] {
    core::array::from_fn(|k| b.load(Type::I64, p, 8 * k as i32))
}

/// Datum `d`, not NULL, and times the integer `m` if given, added to the state at `slot` (`counted`: with its count word).
fn row(b: &mut FunctionBuilder<'_>, env: &Env, slot: Value, (d, m): (Value, Option<Value>), counted: bool, images: Option<Value>) {
    let flags = HostFlags { may_error: true, touches_memory: true, ..HostFlags::default() };
    let h = match m {
        None => b.declare_host_once("num_dyn::row", &[Type::Ptr, Type::Ptr, Type::Ptr, Type::I64, Type::I64], Some(Type::I64), num_dyn_row as *const () as usize, flags),
        Some(_) => b.declare_host_once("num_dyn::times", &[Type::Ptr, Type::Ptr, Type::Ptr, Type::I64, Type::I64, Type::I64], Some(Type::I64), num_dyn_times as *const () as usize, flags),
    };
    let cur = match images {
        Some(v) => v,
        None => b.iconst(Type::Ptr, 0),
    };
    let c = b.iconst(Type::I64, counted as i64);
    let done = b.call_host(h, &[env.ctx, slot, cur, d, c, m.unwrap_or(c)][..5 + m.is_some() as usize], Some(Type::I64)).expect("returns whether it was kept");
    let failed = b.icmp(IntCond::Eq, done, env.zero);
    let e = b.iconst(Type::I64, gravity_abi::status::raise::bit(gravity_abi::status::raise::HOST) as i64);
    let l_ok = b.create_block(&[]);
    b.cond_br(failed, (env.l_raise, &[e]), (l_ok, &[]));
    b.switch_to(l_ok);
}

/// The `words` words of a slot no row has reached, set to the identity's.
pub(crate) fn zero_new(b: &mut FunctionBuilder<'_>, env: &Env, base: Value, off: i32, valid: gravity_expr::emit::CellValid, words: i32) {
    let held = crate::ops::shared::slots::slot_ok(b, env, base, valid);
    let (l_new, l_add) = (b.create_block(&[]), b.create_block(&[]));
    b.cond_br(held, (l_add, &[]), (l_new, &[]));
    b.switch_to(l_new);
    (0..words).for_each(|k| b.store(base, off + 8 * k, env.zero));
    b.br(l_add, &[]);
    b.switch_to(l_add);
}

/// `step` with the end's image cursor (dict/minmax_code.rs `step_with`), which the side values are copied to.
pub(crate) fn step_with(b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>, args: &[CellRef<'_>], images: Option<Value>) {
    if !matches!(args.len(), 1 | 2) {
        crate::refuse!(env.node, Reason::Bug { payload: "a numeric sum over other than one argument or its two factors" });
    }
    let (d, mut ok) = crate::ops::agg::trans::args::args_ok(b, env, a, &args[..1]);
    let m = args.get(1).map(|y| {
        let (m, m_ok) = crate::ops::agg::trans::args::args_ok(b, env, a, core::slice::from_ref(y));
        ok = b.int_bin(IntBinOp::And, ok, m_ok);
        if y.cell.typid == INT8OID {
            return m;
        }
        let low = b.conv(ConvOp::Trunc, Type::I32, m);
        b.conv(ConvOp::Sext, Type::I64, low)
    });
    let (l_do, l_out): (Block, Block);
    match acc {
        Acc::Slot { base, off, valid } => {
            (l_do, l_out) = (b.create_block(&[]), b.create_block(&[]));
            b.cond_br(ok, (l_do, &[]), (l_out, &[]));
            b.switch_to(l_do);
            if !env.rec_zeroed {
                zero_new(b, env, base, off, valid, if avg(a) { 4 } else { 3 });
            }
            let slot = b.ptr_add(base, env.zero, 1, off);
            row(b, env, slot, (d, m), avg(a), images);
            let t = b.bconst(true);
            crate::ops::shared::slots::mark(b, env, base, valid, t);
            b.br(l_out, &[]);
            b.switch_to(l_out);
        }
        Acc::Regs(r) => {
            (l_do, l_out) = (b.create_block(&[]), b.create_block(&[Type::I64; WORDS]));
            b.cond_br(ok, (l_do, &[]), (l_out, &r[..WORDS]));
            b.switch_to(l_do);
            let p = spill(b, &[r[0], r[1], r[2], r[3]]);
            row(b, env, p, (d, m), true, images);
            let w = reload(b, p);
            b.br(l_out, &w);
            b.switch_to(l_out);
            r[..WORDS].copy_from_slice(&b.block_params(l_out)[..WORDS]);
        }
    }
}

impl FoldClass for NumDynSum {
    fn shape(&self, a: &AggDecl<'_>) -> AccShape {
        AccShape { words: WORDS as u8, bytes: if avg(a) { 32 } else { 24 }, align: 8 }
    }

    fn record_only(&self, _a: &AggDecl<'_>) -> bool {
        true
    }

    fn init(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>) {
        store(b, env, a, acc, [env.zero; WORDS]);
    }

    fn step(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>, args: &[CellRef<'_>]) {
        step_with(b, env, a, acc, args, None);
    }

    fn merge(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, into: Acc<'_>, from: Acc<'_>) {
        let (x, y) = (load(b, env, a, &into), load(b, env, a, &from));
        let (p, q) = (spill(b, &x), spill(b, &y));
        let h = b.declare_host_once("num_dyn::merge", &[Type::Ptr; 2], None, num_dyn_merge as *const () as usize, HostFlags { touches_memory: true, ..HostFlags::default() });
        b.call_host(h, &[p, q], None);
        let w = reload(b, p);
        store(b, env, a, into, w);
    }

    fn finish(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>) -> (Value, Value) {
        let w = load(b, env, a, &acc);
        let none = b.icmp(IntCond::Eq, w[3], env.zero);
        let ctx = b.conv(gravity_ir::ConvOp::PtrToInt, Type::I64, env.ctx);
        let n = if avg(a) { w[3] } else { env.zero };
        let v = crate::ops::agg::trans::slots::host_final(b, env, "num_dyn::final", num_dyn_final as *const () as usize, &[w[0], w[1], w[2], n, ctx], none);
        (v, none)
    }
}
