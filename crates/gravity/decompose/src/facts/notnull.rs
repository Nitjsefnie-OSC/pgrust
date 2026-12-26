//! Plan facts: the columns of a plan node's rows that are never NULL: a NOT NULL column of a scanned relation, a
//! `row_number()`, `rank()` or `dense_rank()`, a `count`, through the nodes that hand a column on as it is. Whatever the
//! walk does not know may be NULL.
use types_nodes::jointype::JoinType::{JOIN_ANTI, JOIN_INNER, JOIN_LEFT, JOIN_RIGHT, JOIN_SEMI};
use types_nodes::list::NodeList;
use types_nodes::plannodes::PlannedStmt;
use types_nodes::primnodes::{INNER_VAR, OUTER_VAR};
use types_nodes::{Node, NodeTag};

use crate::catalog::Facts;

/// How deep the walk follows a column (`record.rs` `DEPTH`).
const DEPTH: u8 = 32;

/// pg_proc.dat: `row_number`, `rank`, `dense_rank`; `count(any)`, `count(*)`.
const RANKS: [u32; 3] = [3100, 3101, 3102];
const COUNTS: [u32; 2] = [2147, 2803];

/// Bit `c` for each of the first 64 columns of target list `cols` that is never NULL; `cols` is a plan node's own list, by
/// its address: 0 for any other.
pub fn columns<'p>(stmt: &'p PlannedStmt<'p>, f: &dyn Facts, cols: &NodeList<'_>) -> u64 {
    let mut node = None;
    crate::rerun::each_plan_node(stmt, &mut |n| {
        if node.is_none() && n.as_plan().is_some_and(|p| core::ptr::eq(core::ptr::from_ref(&p.targetlist).cast::<()>(), core::ptr::from_ref(cols).cast::<()>())) {
            node = Some(n);
        }
    });
    let Some(n) = node else { return 0 };
    (0..cols.len().min(64)).filter(|&c| never(stmt, f, n, c as i16 + 1, DEPTH)).fold(0, |m, c| m | 1 << c)
}

/// Column `col` of plan node `n`'s rows is never NULL.
fn never<'p>(stmt: &'p PlannedStmt<'p>, f: &dyn Facts, n: Node<'p>, col: i16, depth: u8) -> bool {
    crate::walk::stack_check(); // D3748
    let Some(depth) = depth.checked_sub(1) else { return false };
    if let Some(arms) = n.as_append().map(|a| &a.appendplans).or_else(|| n.as_merge_append().map(|m| &m.mergeplans)) {
        return !arms.is_nil() && arms.iter().all(|a| never(stmt, f, a, col, depth));
    }
    let Some(p) = n.as_plan() else { return false };
    let Some(te) = p.targetlist.iter().filter_map(|t| t.as_target_entry()).find(|t| t.resno == col) else { return false };
    let e = super::record::relabels(te.expr);
    if let Some(w) = e.as_window_func() {
        // a run condition that has ended leaves the rows above it without a value
        return RANKS.contains(&w.winfnoid) && n.as_window_agg().is_some_and(|w| w.runCondition.is_nil());
    }
    if let Some(a) = e.as_aggref() {
        return COUNTS.contains(&a.aggfnoid) && n.as_agg().is_some_and(|a| a.gravity_rewrite.is_none());
    }
    let Some(v) = e.as_var().filter(|v| v.varlevelsup == 0 && v.varattno > 0 && v.varnullingrels.is_empty()) else { return false };
    let (outer, inner) = hands_on(n);
    match v.varno {
        OUTER_VAR => outer && p.lefttree.is_some_and(|l| never(stmt, f, l, v.varattno, depth)),
        INNER_VAR => inner && p.righttree.is_some_and(|r| never(stmt, f, r, v.varattno, depth)),
        scan => match n.node_tag() {
            NodeTag::T_SubqueryScan => n.as_subquery_scan().is_some_and(|s| s.scan.scanrelid as i32 == scan && s.subplan.is_some_and(|sp| never(stmt, f, sp, v.varattno, depth))),
            NodeTag::T_CteScan => n.as_cte_scan().is_some_and(|c| c.scan.scanrelid as i32 == scan && crate::rerun::subplan_root(stmt, c.ctePlanId).is_some_and(|r| never(stmt, f, r, v.varattno, depth))),
            NodeTag::T_SeqScan | NodeTag::T_IndexScan => {
                let rti = n.as_seq_scan().map(|s| s.scan.scanrelid).or_else(|| n.as_index_scan().map(|s| s.scan.scanrelid));
                let rel = usize::try_from(scan - 1).ok().filter(|_| rti == Some(scan as u32)).and_then(|i| stmt.rtable.iter().nth(i)).and_then(|r| r.as_range_tbl_entry()).map_or(0, |r| r.relid);
                rel != 0 && f.att(rel, v.varattno).is_some_and(|a| a.notnull)
            }
            _ => false,
        },
    }
}

/// Whether node `n` hands its outer and its inner input's columns on as they are: a grouping set or the far side of an
/// outer join may put a NULL in their place.
fn hands_on(n: Node<'_>) -> (bool, bool) {
    let join = n.as_hash_join().map(|j| j.join.jointype).or_else(|| n.as_merge_join().map(|j| j.join.jointype)).or_else(|| n.as_nest_loop().map(|j| j.join.jointype));
    match n.node_tag() {
        NodeTag::T_Hash | NodeTag::T_Sort | NodeTag::T_IncrementalSort | NodeTag::T_Material | NodeTag::T_Limit | NodeTag::T_Unique | NodeTag::T_WindowAgg => (true, false),
        NodeTag::T_Agg => (n.as_agg().is_some_and(|a| a.numCols > 0 && a.groupingSets.is_nil() && a.chain.is_nil() && a.gravity_rewrite.is_none()), false),
        NodeTag::T_HashJoin | NodeTag::T_MergeJoin | NodeTag::T_NestLoop => match join {
            Some(JOIN_INNER) => (true, true),
            Some(JOIN_LEFT | JOIN_SEMI | JOIN_ANTI) => (true, false),
            Some(JOIN_RIGHT) => (false, true),
            _ => (false, false),
        },
        _ => (false, false),
    }
}
