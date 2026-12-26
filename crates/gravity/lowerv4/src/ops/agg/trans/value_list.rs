//! Road `agg.value_list` (decompose agg `cell`): percentile_cont over float8 in a hashed group, or in one that absorbed
//! its key Sort. The group's record keeps the values in a list (abi `NumDyn`'s side chain in an `AvgNumDyn` slot, its sum
//! words 0, its count the values'), each as an integer that orders as PostgreSQL orders the float, and the final selects
//! the two ranks it reads. A percentile depends on the group's values alone, so no Sort has to bring a group's rows
//! together. Calls that PostgreSQL gives one transition state (`aggtransno`) read one list (`GroupRec::share`): the first
//! steps it. The answer stays in the call's own slot (`finish`), where a later pass over the group reads it. A row steps
//! into its record alone (`record_only`). Owner M1-FOLD.
mod raw;

use gravity_decompose::ops::shared::agg::AggDecl;
use gravity_decompose::ops::shared::agg_class::{Class, Trans};
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{ConvOp, HostFlags, IntBinOp, IntCond, Type, Value};
use gravity_kernels::ops::agg::trans::hosted::DIRECT_NULL;

use crate::admit::refusal::Reason;
use crate::face::fold::{Acc, AccShape, FoldClass};
use crate::frame::env::Env;
use crate::ops::agg::numeric::num_dyn;
use crate::ops::Table;
use crate::rep::CellRef;
use gravity_expr::emit::CellValid;

crate::strategies! {
    /// percentile_cont over float8 as a list of the group's values in its record (this file; decompose reads the road, on
    /// by default: named off plainly, the group keeps its Sort and the call its hosted state).
    VALUE_LIST = 168, "agg.value_list", NumAny;
}

pub(crate) const ROWS: Table = Table { strategies: &[(VALUE_LIST, &())], ..crate::ops::NONE };

struct ValueList;
static LIST: ValueList = ValueList;

/// Whether decompose gave `a` a list.
pub(crate) fn listed(a: &AggDecl<'_>) -> bool {
    matches!(a.class, Class::OrderedSet(_)) && matches!(a.trans, Trans::Abi(_))
}

/// The class of `a` where decompose gave it a list.
pub(crate) fn of(a: &AggDecl<'_>) -> Option<&'static dyn FoldClass> {
    listed(a).then_some(&LIST as &dyn FoldClass)
}

fn failed(b: &mut FunctionBuilder<'_>, env: &Env, done: Value) {
    let bad = b.icmp(IntCond::Eq, done, env.zero);
    let e = b.iconst(Type::I64, gravity_abi::status::raise::bit(gravity_abi::status::raise::HOST) as i64);
    let l_ok = b.create_block(&[]);
    b.cond_br(bad, (env.l_raise, &[e]), (l_ok, &[]));
    b.switch_to(l_ok);
}

/// `step` with the end's image cursor (dict/minmax_code.rs `step_with`), which the list's nodes come from.
pub(crate) fn step_with(b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>, args: &[CellRef<'_>], images: Option<Value>) {
    let Acc::Slot { base, off, valid } = acc else {
        crate::refuse!(env.node, Reason::Bug { payload: "a value list outside its record" })
    };
    let (d, ok) = crate::ops::agg::trans::args::args_ok(b, env, a, args);
    let (l_do, l_out) = (b.create_block(&[]), b.create_block(&[]));
    b.cond_br(ok, (l_do, &[]), (l_out, &[]));
    b.switch_to(l_do);
    if !env.rec_zeroed {
        num_dyn::zero_new(b, env, base, off, valid, 4);
    }
    let slot = b.ptr_add(base, env.zero, 1, off);
    let flags = HostFlags { may_error: true, touches_memory: true, ..HostFlags::default() };
    let h = b.declare_host_once("value_list::row", &[Type::Ptr, Type::Ptr, Type::Ptr, Type::I64], Some(Type::I64), raw::list_row as *const () as usize, flags);
    let cur = match images {
        Some(v) => v,
        None => b.iconst(Type::Ptr, 0),
    };
    let done = b.call_host(h, &[env.ctx, slot, cur, d], Some(Type::I64)).expect("returns whether it was kept");
    failed(b, env, done);
    let t = b.bconst(true);
    crate::ops::shared::slots::mark(b, env, base, valid, t);
    b.br(l_out, &[]);
    b.switch_to(l_out);
}

/// `a`'s final over the list in `list`, kept in `a`'s own slot `own` of the same record: a group's row is made again by the
/// pass that orders the groups, by the one that tests HAVING and by the drain, and each would rank the list anew.
pub(crate) fn finish(b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, list: Acc<'_>, own: (Value, i32, CellValid), direct: &[(Value, Value)]) -> (Value, Value) {
    let &[(p, given)] = direct else { crate::refuse!(env.node, Reason::Bug { payload: "a percentile with other than one fraction" }) };
    let w = num_dyn::load(b, env, a, &list);
    let (base, off, valid) = own;
    // the slot of a call that reads another's list was never stepped: its words are none until a final marks it
    let held = crate::ops::shared::slots::slot_ok(b, env, base, valid);
    let held = b.conv(ConvOp::Zext, Type::I64, held);
    // PostgreSQL's order: a NULL fraction is NULL, one out of range raises, no value is NULL
    let null = b.iconst(Type::I64, DIRECT_NULL as i64);
    let none = b.icmp(IntCond::Eq, given, null);
    let (l_call, l_out) = (b.create_block(&[]), b.create_block(&[Type::I64]));
    b.cond_br(none, (l_out, &[env.zero]), (l_call, &[]));
    b.switch_to(l_call);
    let flags = HostFlags { may_error: true, touches_memory: true, ..HostFlags::default() };
    let h = b.declare_host_once("value_list::cont", &[Type::I64, Type::I64, Type::I64, Type::Ptr, Type::I64], Some(Type::I64), raw::list_cont as *const () as usize, flags);
    let slot = b.ptr_add(base, env.zero, 1, off);
    let done = b.call_host(h, &[w[2], w[3], p, slot, held], Some(Type::I64)).expect("returns its status");
    failed(b, env, done);
    let some = b.icmp(IntCond::Ne, w[3], env.zero);
    crate::ops::shared::slots::mark(b, env, base, valid, some);
    let v = b.load(Type::I64, slot, 0);
    let v = b.select(some, v, env.zero);
    b.br(l_out, &[v]);
    b.switch_to(l_out);
    let v = b.block_params(l_out)[0];
    let empty = b.icmp(IntCond::Eq, w[3], env.zero);
    (v, b.int_bin(IntBinOp::Or, none, empty))
}

impl FoldClass for ValueList {
    fn shape(&self, a: &AggDecl<'_>) -> AccShape {
        num_dyn::SUM.shape(a)
    }

    fn record_only(&self, _a: &AggDecl<'_>) -> bool {
        true
    }

    fn init(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>) {
        num_dyn::SUM.init(b, env, a, acc);
    }

    fn step(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>, args: &[CellRef<'_>]) {
        step_with(b, env, a, acc, args, None);
    }

    fn merge(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, into: Acc<'_>, from: Acc<'_>) {
        num_dyn::SUM.merge(b, env, a, into, from);
    }

    fn finish(&self, _b: &mut FunctionBuilder<'_>, env: &mut Env, _a: &AggDecl<'_>, _acc: Acc<'_>) -> (Value, Value) {
        crate::refuse!(env.node, Reason::Bug { payload: "a percentile finished without its fraction" })
    }

    fn finish_direct(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, a: &AggDecl<'_>, acc: Acc<'_>, direct: &[(Value, Value)]) -> (Value, Value) {
        let Acc::Slot { base, off, valid } = acc else {
            crate::refuse!(env.node, Reason::Bug { payload: "a value list outside its record" })
        };
        finish(b, env, a, acc, (base, off, valid), direct)
    }

    /// Two percentiles of one transition state.
    fn shares(&self, first: &AggDecl<'_>, other: &AggDecl<'_>) -> bool {
        listed(first) && listed(other)
    }
}
