//! A subquery keeps the rows of a window that a test on it lets through:
//!
//! ```sql
//! SELECT .. FROM (SELECT t.c, .. row_number() OVER (PARTITION BY t.k ORDER BY ..) = 1 AS first FROM t JOIN ..) w
//!  WHERE w.c IS DISTINCT FROM w.first
//! ```
//!
//! For a row that has its partition to itself the window's answer is known before it runs: a row number or a rank is 1. Where
//! that makes the tested output a constant, such a row fails the test exactly where `t.c` holds that constant. A row whose key
//! is alone in the whole of `t` is alone in its partition too, since what stands between the scan and the window only drops
//! rows. [`mark`] tells the scan (`SeqScan.lone_rows`: the tested column, the constant, the key's columns); it finds the keys
//! that stand alone in a first pass and hands no such row on (gravity_hosts heap_source/lone.rs), or ignores the mark: every
//! operator above gives the same answer with or without those rows.
//!
//! Admission:
//! - the plan is a WindowAgg, without a run condition, over a Sort, over hash joins that keep or drop the rows of their outer
//!   side (inner or left, a unique inner), over the scan;
//! - every window function is `row_number`, `rank` or `dense_rank`;
//! - every partition key is a column of the scan whose type's equality is the equality of its bytes;
//! - every expression on the way is raise-free (decorrelate.rs `eager_safe`): a dropped row does not evaluate it.
//!
//! [`estimate`] tells the planner before that how few rows such a test keeps, so that the join above looks them up.
use types_error::PgResult;
use types_nodes::list::NodeList;
use types_nodes::plannodes::SeqScan;
use types_nodes::primnodes::Var;
use types_nodes::Node;
use types_nodes::jointype::JoinType::{JOIN_INNER, JOIN_LEFT};

use crate::decorrelate::eager_safe;
use crate::run::PlannerRun;

const BOOL: u32 = 16;
const BOOL_EQ: u32 = 91;
/// `row_number`, `rank` and `dense_rank`: 1 for a partition's only row.
const RANKS: [u32; 3] = [3100, 3101, 3102];

/// `n` with each rank's call a constant 1; `None`: it has none.
fn alone<'mcx>(mcx: mcx::Mcx<'mcx>, n: Node<'mcx>) -> PgResult<Option<Node<'mcx>>> {
    match n.as_window_func() {
        Some(w) if RANKS.contains(&w.winfnoid) => Ok(Some(Node::mk_const(mcx, 20, -1, 0, 8, datum::Datum::from_i64(1), false, true)?)),
        Some(_) => Ok(None),
        None => nodes_core::expression_tree_mutator(mcx, n, &mut |c| alone(mcx, c)),
    }
}

/// Equal values of the type under the collation are equal bytes.
fn equal_bytes(typid: u32, coll: u32) -> PgResult<bool> {
    // bool, bytea, int8, int2, int4, oid, date, timestamp, timestamptz, uuid; text and varchar
    Ok(match typid {
        16 | 17 | 20 | 21 | 23 | 26 | 1082 | 1114 | 1184 | 2950 => true,
        25 | 1043 => coll != 0 && lsyscache::get_collation_isdeterministic(coll)?,
        _ => false,
    })
}

fn all_safe(list: &NodeList<'_>) -> PgResult<bool> {
    for n in list {
        if !eager_safe(n.as_target_entry().map_or(n, |t| t.expr))? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The plan `subplan` of a subquery scanned as `relid` under `qual`: its scan is marked where the module's admission holds.
pub(crate) fn mark<'mcx>(mcx: mcx::Mcx<'mcx>, subplan: Node<'mcx>, relid: u32, qual: &NodeList<'mcx>) -> PgResult<()> {
    let Some(w) = subplan.as_window_agg().filter(|w| w.partNumCols > 0 && w.runCondition.is_nil() && w.plan.qual.is_nil()) else { return Ok(()) };
    let Some(sort) = w.plan.lefttree.and_then(|n| n.as_sort()) else { return Ok(()) };
    let tests = || qual.iter().filter_map(|q| q.as_distinct_expr()).filter(|d| d.opno == BOOL_EQ);
    if tests().next().is_none() || !all_safe(qual)? {
        return Ok(());
    }
    let mut at = sort.plan.lefttree;
    let (node, scan) = loop {
        let Some(n) = at else { return Ok(()) };
        if let Some(s) = n.as_seq_scan() {
            break (n, s);
        }
        let Some(j) = n.as_hash_join().filter(|j| j.join.inner_unique && matches!(j.join.jointype, JOIN_INNER | JOIN_LEFT)) else { return Ok(()) };
        if !all_safe(&j.hashclauses)? || !all_safe(&j.join.joinqual)? || !all_safe(&j.join.plan.qual)? || !all_safe(&j.join.plan.targetlist)? {
            return Ok(());
        }
        at = j.join.plan.lefttree;
    };
    if scan.scan.plan.parallel_aware || !all_safe(&scan.scan.plan.qual)? || !all_safe(&scan.scan.plan.targetlist)? {
        return Ok(());
    }
    let column = |n: Node<'mcx>| -> Option<&'mcx Var<'mcx>> { n.as_var().filter(|v| v.varno == scan.scan.scanrelid as i32 && v.varlevelsup == 0 && v.varattno > 0) };
    let mut keys = Vec::with_capacity(w.partColIdx.len()); // alloc: planner
    for (&i, &coll) in w.partColIdx.iter().zip(w.partCollations) {
        let key = sort.plan.targetlist.nth(i as usize - 1).as_target_entry().and_then(|t| column(t.expr));
        match key {
            Some(v) if equal_bytes(v.vartype, coll)? => keys.push(v.varattno),
            _ => return Ok(()),
        }
    }
    let mut outputs = Vec::with_capacity(w.plan.targetlist.len()); // alloc: planner
    for t in &w.plan.targetlist {
        let e = t.as_target_entry().expect("tlist cell").expr;
        let e = alone(mcx, e)?.unwrap_or(e);
        if !eager_safe(e)? {
            return Ok(());
        }
        outputs.push(e);
    }
    let output = |n: Node<'mcx>| n.as_var().filter(|v| v.varno == relid as i32 && v.varlevelsup == 0 && v.varattno > 0).map(|v| outputs[v.varattno as usize - 1]);
    for d in tests() {
        let (Some(a), Some(b)) = (output(d.args.nth(0)), output(d.args.nth(1))) else { continue };
        for (was, now) in [(a, b), (b, a)] {
            let Some(was) = column(was).filter(|v| v.vartype == BOOL) else { continue };
            let now = clauses::eval_const_expressions(mcx, now)?;
            let Some(now) = now.as_const().filter(|c| !c.constisnull) else { continue };
            let lone = [was.varattno, now.constvalue.as_bool() as i16].into_iter().chain(keys);
            let mut rows = mcx::PgVec::new_in(mcx);
            lone.for_each(|a| rows.push(a));
            let rows = mcx::vec_borrow_in(mcx, rows)?;
            // SAFETY: the plan this planner invocation just made; no borrow of the scan is read past this write.
            unsafe { node.with_mut::<SeqScan, _>(|s| s.lone_rows = rows) };
            fires::fire("plan.lone_rows");
            return Ok(());
        }
    }
    Ok(())
}

/// The value an output holds in its partition's first row, and the number of the window it ranks by.
fn at_first<'mcx>(mcx: mcx::Mcx<'mcx>, e: Node<'mcx>) -> PgResult<Option<(bool, u32)>> {
    struct Winref(Option<u32>);
    impl<'m> nodes_core::NodeWalker<'m> for Winref {
        fn visit(&mut self, n: Node<'m>) -> PgResult<bool> {
            if let Some(w) = n.as_window_func() {
                self.0 = Some(w.winref);
                return Ok(true);
            }
            nodes_core::expression_tree_walker(n, self)
        }
    }
    use nodes_core::NodeWalker;
    let mut w = Winref(None);
    w.visit(e)?;
    let (Some(winref), Some(first)) = (w.0, alone(mcx, e)?) else { return Ok(None) };
    let first = clauses::eval_const_expressions(mcx, first)?;
    Ok(first.as_const().filter(|c| c.consttype == BOOL && !c.constisnull).map(|c| (c.constvalue.as_bool(), winref)))
}

/// The selectivity of `w.c IS DISTINCT FROM w.first` over the subquery `rel`, planned already: `first` holds one value in a
/// partition's first row, of which there are as many as groups of the partition's key, and the other in the rest.
/// PostgreSQL knows nothing of a computed output and says a half.
pub(crate) fn estimate(run: &mut PlannerRun<'_>, rel: types_pathnodes::RelId) -> PgResult<()> {
    let mcx = run.mcx;
    let relid = run.root.rel(rel).relid as i32;
    let Some(idx) = run.root.rel(rel).subroot_idx else { return Ok(()) };
    for i in 0..run.root.rel(rel).baserestrictinfo.len() {
        let rinfo = run.root.rel(rel).baserestrictinfo[i];
        let clause = *run.root.expr_node(run.root.rinfo(rinfo).clause);
        let Some(d) = clause.as_distinct_expr().filter(|d| d.opno == BOOL_EQ) else { continue };
        let att = |n: Node<'_>| n.as_var().filter(|v| v.varno == relid && v.varlevelsup == 0 && v.varattno > 0).map(|v| v.varattno);
        let (Some(a), Some(b)) = (att(d.args.nth(0)), att(d.args.nth(1))) else { continue };
        run.swap_with_rel_subroot(idx);
        let sel = differ(run, mcx, a, b);
        run.swap_with_rel_subroot(idx);
        if let Some(sel) = sel? {
            run.root.rinfo_mut(rinfo).norm_selec = sel;
            fires::fire("plan.lone_rows_estimate");
        }
    }
    Ok(())
}

/// `estimate` inside the subquery, whose outputs `a` and `b` are compared.
fn differ<'mcx>(run: &mut PlannerRun<'mcx>, mcx: mcx::Mcx<'mcx>, a: i16, b: i16) -> PgResult<Option<f64>> {
    let parse = run.parse();
    if parse.setOperations.is_some() || !parse.groupClause.is_nil() || parse.hasAggs || !parse.distinctClause.is_nil() {
        return Ok(None);
    }
    let output = |n: i16| parse.targetList.iter().filter_map(|t| t.as_target_entry()).find(|t| t.resno == n && !t.resjunk).map(|t| t.expr);
    let (Some(a), Some(b)) = (output(a), output(b)) else { return Ok(None) };
    let (was, (first, winref)) = match (at_first(mcx, a)?, at_first(mcx, b)?) {
        (None, Some(f)) if !clauses::contain_window_function(a)? => (a, f),
        (Some(f), None) if !clauses::contain_window_function(b)? => (b, f),
        _ => return Ok(None),
    };
    let Some(window) = parse.windowClause.iter().filter_map(|w| w.as_window_clause()).find(|w| w.winref == winref) else { return Ok(None) };
    let mut keys = Vec::with_capacity(window.partitionClause.len()); // alloc: planner
    for c in &window.partitionClause {
        let e = crate::pathkeys::get_sortgroupclause_expr(c.as_sort_group_clause().expect("partitionClause cell"), &parse.targetList);
        keys.push((run.intern_expr(e), e));
    }
    let last = crate::planmain::fetch_final_rel(run);
    let rows = run.root.path(run.root.rel(last).cheapest_total_path.expect("a planned subquery has a cheapest path")).base().rows.max(1.0);
    let groups = if keys.is_empty() { 1.0 } else { crate::selfuncs::estimate_num_groups(run, &keys, rows)? };
    let mut most = 1.0;
    for k in &keys {
        most *= crate::selfuncs::estimate_num_groups(run, core::slice::from_ref(k), rows)?;
    }
    let holds = crate::clausesel::clause_selectivity_node(run, was, 0, types_pathnodes::JOIN_INNER, None)?.clamp(0.0, 1.0);
    let same = if first { holds } else { 1.0 - holds };
    let firsts = first_share(same, groups, most, rows);
    Ok(Some(differing(same, firsts)))
}

/// The share of rows whose column, holding the first rows' value in `same` of them, differs from the truth, `firsts`. An
/// earlier answer to the same question differs in little more than the two shares do, an unrelated column in as many as
/// chance gives: the middle is wrong by a factor of two at most where chance rules.
fn differing(same: f64, firsts: f64) -> f64 {
    let chance = same * (1.0 - firsts) + firsts * (1.0 - same);
    (((same - firsts).abs() + chance) / 2.0).clamp(0.0, 1.0)
}

/// The share of first rows among `rows`. The groups of several columns are known within bounds only: `estimate_num_groups` caps
/// them at a tenth of the table (`groups`), and there are at most as many as the product of the columns' values (`most`). A
/// column compared with a partition's first row most often holds an earlier answer to the same question, so its own share of
/// that value (`same`) is taken where it lies between the two.
fn first_share(same: f64, groups: f64, most: f64, rows: f64) -> f64 {
    same.clamp((groups / rows).min(1.0), (most.max(groups) / rows).min(1.0))
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_column_differs_between_an_earlier_answer_and_chance() {
        let d = super::differing;
        assert_eq!(d(0.5, 0.5), 0.25);
        assert_eq!(d(1.0, 0.25), 0.75, "a column of one value: the rows that are not first");
        assert!((d(0.97, 0.97) - 0.0291).abs() < 1e-9);
    }

    #[test]
    fn the_first_rows_share_stays_within_what_the_keys_allow() {
        let f = super::first_share;
        assert_eq!(f(0.97, 200.0, 200.0, 1000.0), 0.2, "one key: its groups");
        assert_eq!(f(0.97, 100.0, 1e9, 1000.0), 0.97, "several keys: the column's share");
        assert_eq!(f(0.97, 100.0, 500.0, 1000.0), 0.5, "no more than the keys' product");
        assert_eq!(f(0.01, 100.0, 1e9, 1000.0), 0.1, "no fewer than the capped groups");
    }
}
