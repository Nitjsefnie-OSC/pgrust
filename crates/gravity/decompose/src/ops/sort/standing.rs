//! An Incremental Sort whose input stands in its whole order already is no sort: its rows go on as they come. PostgreSQL
//! plans it where the planner's path keys do not say so, and streams it; a breaker here writes every row out for nothing.
//! Two inputs say so by what they are:
//! - a MergeAppend ordered by the sort's presorted keys, every child holding one constant in each key past them (a UNION
//!   ALL's literal column): the merge takes those keys behind its own (`merged`), whatever order the children stand in;
//! - a window step that keeps no partition (`Op::Running`), the presorted keys its partition's and the one key past them
//!   its running count, which never falls inside a partition (`rising`).
use types_nodes::plannodes::Sort;
use types_nodes::Node;
use types_nodes::NodeTag;

use crate::graph::{Col, Op, Order, OrderKey, MAX_ORDER_KEYS};
use crate::ops::shared::order::{leads_with, order_of, projection, step};
use crate::ops::shared::sort::SortKey;
use crate::ops::window::{WinFnKind, WindowDesc};
use crate::walk::{Builder, Open};

/// Column `resno` of plan `n` is one constant in every row: its target list's own, or its input's it hands on.
fn constant(n: Node<'_>, resno: i16) -> bool {
    crate::walk::stack_check();
    let Some(p) = n.as_plan() else { return false };
    let Some(e) = usize::try_from(resno - 1).ok().filter(|&i| i < p.targetlist.len()).and_then(|i| p.targetlist.nth(i).as_target_entry()) else { return false };
    let Some(v) = e.expr.as_var() else { return e.expr.as_const().is_some() };
    let below = match n.node_tag() {
        NodeTag::T_SubqueryScan => n.as_subquery_scan().and_then(|s| s.subplan),
        NodeTag::T_Sort | NodeTag::T_IncrementalSort | NodeTag::T_Material => p.lefttree,
        _ => None,
    };
    v.varlevelsup == 0 && v.varattno > 0 && below.is_some_and(|b| constant(b, v.varattno))
}

/// The MergeAppend (its node id) under Incremental Sort `s` that takes the sort's keys past its own (the file's head).
pub(super) fn merged(s: &Sort<'_>, presorted: u8) -> Option<i32> {
    let m = s.plan.lefttree?.as_merge_append()?;
    let (n, all) = (usize::try_from(m.numCols).ok()?, s.sortColIdx.len());
    let same = |i: usize| m.sortColIdx[i] == s.sortColIdx[i] && m.sortOperators[i] == s.sortOperators[i] && m.nullsFirst[i] == s.nullsFirst[i] && m.collations.get(i) == s.collations.get(i);
    let full = [m.sortColIdx.len(), m.sortOperators.len(), m.nullsFirst.len()].iter().all(|&l| l >= n) && s.sortOperators.len() == all && s.nullsFirst.len() == all;
    (full && n == presorted as usize && n < all && (0..n).all(same) && (n..all).all(|i| m.mergeplans.iter().all(|c| constant(c, s.sortColIdx[i])))).then_some(m.plan.plan_node_id)
}

/// The order of a running window step's rows by its partition keys, then by its count `key` (`RunningDesc::rises`); `o`,
/// the order they come in, where its first keys are not the partition's.
pub(crate) fn risen(o: Order, win: &WindowDesc<'_>, key: OrderKey) -> Order {
    let n = win.partition.len();
    if n >= MAX_ORDER_KEYS || o.keys().len() < n || !o.keys()[..n].iter().zip(&o.fams).all(|(k, &fam)| fam == 0 && win.partition.iter().any(|p| Col::outer(p.resno) == k.col)) {
        return o;
    }
    let mut out = Order { n: n as u8, ..o };
    out.push(key);
    out
}

/// `open`'s rows stand in the order of `keys`, all but the last of them presorted: no sort is wanted.
pub(super) fn stands<'p>(b: &Builder<'p, '_>, open: &mut Open<'p>, keys: &[SortKey]) -> bool {
    if open.union.is_some() || keys.len() > MAX_ORDER_KEYS || keys.iter().any(|k| k.own_family || k.eq_tie || k.per_row || k.no_proc.is_some()) {
        return false;
    }
    let mut want = Order::NONE;
    for k in keys {
        want.push(OrderKey { col: Col::outer(k.resno), desc: k.desc, nulls_first: k.nulls_first });
    }
    let leads = |open: &Open<'p>| leads_with(&order_of(b, open), projection(open), want.keys(), true);
    if leads(open) {
        return true;
    }
    let Some((at, key)) = rising(b, open, want.keys()) else { return false };
    let mut rises = |open: &mut Open<'p>, k: Option<OrderKey>| {
        if let Op::Running(d) = &mut open.ops[at] {
            d.rises = k;
        }
    };
    rises(open, Some(key));
    let ok = leads(open);
    if !ok {
        rises(open, None);
    }
    ok
}

/// The window step of `open` (its op) whose count is the last of the ascending keys `want`, and that count's key there.
fn rising<'p>(b: &Builder<'p, '_>, open: &Open<'p>, want: &[OrderKey]) -> Option<(usize, OrderKey)> {
    let last = want.last().filter(|k| !k.desc)?;
    let at = open.ops.iter().rposition(|o| matches!(o, Op::Running(_)))?;
    let after = &open.ops[at + 1..];
    let Op::Running(d) = &open.ops[at] else { return None };
    if d.win.partition.len() + 1 != want.len() || !after.iter().all(|o| matches!(o, Op::Project(_) | Op::Filter(_))) {
        return None;
    }
    (0..d.win.functions.len()).filter(|&i| d.win.functions[i].kind == WinFnKind::Aggregate).find_map(|i| {
        let key = OrderKey { col: Col::outer((d.win.natts as usize + i + 1) as i16), ..*last };
        let mut o = Order::NONE;
        o.push(key);
        let o = after.iter().fold(o, |o, op| step(b.facts, &b.graph, o, op));
        (o.keys().first().map(|k| k.col) == Some(last.col)).then_some((at, key))
    })
}
