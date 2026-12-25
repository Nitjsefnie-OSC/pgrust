//! A statement that joins a table to a subquery over that very table, by its primary key, reads one row twice:
//!
//! ```sql
//! UPDATE t SET c = w.v FROM (SELECT t.id, <window or other work> AS v FROM t JOIN ...) w
//!  WHERE t.id = w.id AND t.c IS DISTINCT FROM w.v
//! ```
//!
//! Both scans read under one snapshot, so the row of `t` the join finds is the row the subquery's `t.id` came from. A
//! conjunct over `t` and `w` then holds for the joined row exactly where it holds with the subquery's own row in `t`'s place.
//! The subquery gives the columns that takes, and the conjunct is tested on its rows before the join too, which has the few
//! rows left to look up instead of the whole table. The conjunct itself stays: a row changed since the snapshot is tested
//! again with its new values (EvalPlanQual), as PostgreSQL does.
//!
//! Admission:
//! - `t` and `w` stand in the FROM list itself, the conjuncts in the WHERE; `t` is a plain table without children, sample or
//!   security quals, its primary key not deferrable;
//! - `w` is read by column, never whole, and neither groups, aggregates, deduplicates nor combines, locks no row (a locked row is its newest version, not the
//!   snapshot's), and gives every key column of one and the same scan of `t` as it is;
//! - each key column's equality is the type's btree equality under the column's collation;
//! - the conjunct is raise-free (decorrelate.rs `eager_safe`) and names nothing but columns of `t` and `w`.
//!
//! [`widen`] runs before the Query is sealed, [`imply`] once the join clauses are placed.
use types_error::PgResult;
use types_nodes::list::NodeList;
use types_nodes::parsenodes::{Query, RTEKind, RangeTblEntry};
use types_nodes::primnodes::{Alias, TargetEntry, Var};
use types_nodes::{CmdType, Node, NodeTag};
use types_pathnodes::JOIN_INNER;

use crate::run::PlannerRun;

fn plain_table(rte: &RangeTblEntry<'_>) -> bool {
    rte.rtekind == RTEKind::RTE_RELATION && rte.relkind == types_rel::RELKIND_RELATION && rte.tablesample.is_none() && rte.securityQuals.is_nil()
}

fn gives_its_rows(rte: &RangeTblEntry<'_>, q: &Query<'_>) -> bool {
    !rte.security_barrier
        && rte.securityQuals.is_nil()
        && q.commandType == CmdType::CMD_SELECT
        && q.setOperations.is_none()
        && !q.hasAggs
        && !q.hasGroupRTE
        && q.groupClause.is_nil()
        && q.groupingSets.is_nil()
        && q.distinctClause.is_nil()
        && q.rowMarks.is_nil()
}

fn rte_of<'mcx>(q: &Query<'mcx>, varno: i32) -> &'mcx RangeTblEntry<'mcx> {
    q.rtable.nth(varno as usize - 1).as_range_tbl_entry().expect("rtable cell")
}

/// Output column `att` of `q`, where it is a column of one of its own tables as it is.
fn output_var<'mcx>(q: &Query<'mcx>, att: i16) -> Option<&'mcx Var<'mcx>> {
    let tle = q.targetList.iter().filter_map(|n| n.as_target_entry()).find(|t| t.resno == att && !t.resjunk)?;
    tle.expr.as_var().filter(|v| v.varlevelsup == 0 && v.varattno > 0)
}

/// `(t's column, w's output)` of a conjunct `t.a = w.b` under the type's own equality.
fn key_pair(c: Node<'_>, t: i32, w: i32) -> PgResult<Option<(i16, i16)>> {
    let Some(op) = c.as_op_expr().filter(|o| o.args.len() == 2) else { return Ok(None) };
    let (Some(l), Some(r)) = (op.args.nth(0).as_var(), op.args.nth(1).as_var()) else { return Ok(None) };
    let (a, b) = if l.varno == t && r.varno == w { (l, r) } else { (r, l) };
    if a.varno != t || b.varno != w || a.varlevelsup != 0 || b.varlevelsup != 0 || a.vartype != b.vartype || op.inputcollid != a.varcollid {
        return Ok(None);
    }
    let eq = typcache::lookup_type_cache(a.vartype, typcache::TYPECACHE_EQ_OPR)?.eq_opr();
    Ok((eq != 0 && eq == op.opno).then_some((a.varattno, b.varattno)))
}

/// The scan of `t`'s table inside `q` whose primary key the conjuncts equate with `t`'s: one of its key Vars.
fn own_scan<'mcx>(run: &PlannerRun<'mcx>, q: &Query<'mcx>, relid: types_core::Oid, quals: &NodeList<'mcx>, t: i32, w: i32) -> PgResult<Option<&'mcx Var<'mcx>>> {
    let mut pairs: Vec<(i16, &'mcx Var<'mcx>)> = Vec::new(); // alloc: planner
    for c in quals {
        let Some((a, b)) = key_pair(c, t, w)? else { continue };
        if let Some(v) = output_var(q, b).filter(|v| v.varattno == a) {
            pairs.push((a, v));
        }
    }
    let Some(&(_, v0)) = pairs.first() else { return Ok(None) };
    let scan = rte_of(q, v0.varno);
    if scan.relid != relid || !plain_table(scan) {
        return Ok(None);
    }
    let Some((key, _)) = syscache_seams::pg_constraint_primary_key_attnos::call(run.mcx, relid, false)? else { return Ok(None) };
    let covered = key.iter().all(|k| pairs.iter().any(|(a, v)| a == k && v.varno == v0.varno));
    Ok(covered.then_some(v0))
}

/// `c` with every column of `t` taken from `w`, whose outputs `cols` (the table's column, a Var of the subquery) grow as
/// needed past its first `have`; None where `c` reads anything else, or not both.
fn on_w<'mcx>(run: &PlannerRun<'mcx>, c: Node<'mcx>, t: i32, w: i32, own: &'mcx Var<'mcx>, have: usize, cols: &mut Vec<Node<'mcx>>) -> PgResult<Option<Node<'mcx>>> {
    let (mcx, mut seen, mut other) = (run.mcx, [false; 2], false);
    let mut change = |v: &Var<'mcx>| -> PgResult<Option<Node<'mcx>>> {
        seen[0] |= v.varno == t;
        seen[1] |= v.varno == w;
        if v.varlevelsup != 0 || v.varattno <= 0 || !matches!(v.varno, x if x == t || x == w) {
            other = true;
        }
        if other || v.varno == w {
            return Ok(None);
        }
        let inner = Var { varno: own.varno, varattno: v.varattno, vartype: v.vartype, vartypmod: v.vartypmod, varcollid: v.varcollid, varnosyn: own.varno as u32, varattnosyn: v.varattno, varnullingrels: own.varnullingrels.clone_in(mcx)?, ..*own };
        let at = match cols.iter().position(|c| c.as_var().is_some_and(|c| c.varattno == v.varattno)) {
            Some(i) => i,
            None => {
                cols.push(Node::mk(mcx, inner)?);
                cols.len() - 1
            }
        };
        let resno = (have + at + 1) as i16;
        Ok(Some(Node::mk(mcx, Var { varno: w, varattno: resno, vartype: v.vartype, vartypmod: v.vartypmod, varcollid: v.varcollid, varnosyn: w as u32, varattnosyn: resno, ..Default::default() })?))
    };
    fn walk<'mcx>(mcx: mcx::Mcx<'mcx>, n: Node<'mcx>, change: &mut dyn FnMut(&Var<'mcx>) -> PgResult<Option<Node<'mcx>>>) -> PgResult<Option<Node<'mcx>>> {
        match n.as_var() {
            Some(v) => change(v),
            None => nodes_core::expression_tree_mutator(mcx, n, &mut |c| walk(mcx, c, change)),
        }
    }
    let out = walk(mcx, c, &mut change)?;
    Ok(out.filter(|_| seen == [true; 2] && !other))
}

/// `parse` reads the rows of `w` whole somewhere: its row type is then the statement's to see, and stays as it is.
fn read_whole<'mcx>(parse: &Query<'mcx>, w: i32) -> PgResult<bool> {
    struct W(i32, u32);
    impl<'m> nodes_core::NodeWalker<'m> for W {
        fn visit(&mut self, n: Node<'m>) -> PgResult<bool> {
            if let Some(v) = n.as_var() {
                return Ok(v.varno == self.0 && v.varlevelsup == self.1 && v.varattno <= 0);
            }
            if let Some(q) = n.as_query() {
                self.1 += 1;
                let found = nodes_core::query_tree_walker(q, self, 0);
                self.1 -= 1;
                return found;
            }
            nodes_core::expression_tree_walker(n, self)
        }
    }
    nodes_core::query_tree_walker(parse, &mut W(w, 0), 0)
}

/// The subqueries of `parse` that join a table they read by its primary key give the columns the other conjuncts read of
/// it; the conjuncts over them are kept in `run.root.own_row_quals`.
pub(crate) fn widen<'mcx>(run: &mut PlannerRun<'mcx>, parse: &mut Query<'mcx>) -> PgResult<()> {
    let mcx = run.mcx;
    let Some(jt) = parse.jointree.filter(|j| j.fromlist.len() > 1) else { return Ok(()) };
    let Some(quals) = jt.quals.and_then(|q| q.as_list()).filter(|q| q.len() > 1) else { return Ok(()) };
    let refs = || jt.fromlist.iter().filter(|n| n.node_tag() == NodeTag::T_RangeTblRef).map(|n| n.as_range_tbl_ref().unwrap().rtindex);
    for w in refs() {
        let wnode = parse.rtable.nth(w as usize - 1);
        let rte = wnode.as_range_tbl_entry().expect("rtable cell");
        let Some(q) = rte.subquery.filter(|q| rte.rtekind == RTEKind::RTE_SUBQUERY && gives_its_rows(rte, q)) else { continue };
        // a second table joined to the same subquery so: its conjuncts would want the outputs the first one added
        for t in refs() {
            let table = rte_of(parse, t);
            if t == w || !plain_table(table) || table.inh {
                continue;
            }
            let Some(own) = own_scan(run, q, table.relid, quals, t, w)? else { continue };
            // the new columns stand behind the subquery's own and before its junk ones (a window's or a sort's keys)
            let junk = |n: Node<'mcx>| n.as_target_entry().expect("tlist cell").resjunk;
            let have = q.targetList.iter().take_while(|&n| !junk(n)).count();
            if q.targetList.iter().skip(have).any(|n| !junk(n)) || read_whole(parse, w)? {
                continue;
            }
            let (mut cols, mut implied) = (Vec::new(), Vec::new()); // alloc: planner
            for c in quals {
                if key_pair(c, t, w)?.is_none() && crate::decorrelate::eager_safe(c)? {
                    let mut more = cols.clone();
                    if let Some(on) = on_w(run, c, t, w, own, have, &mut more)? {
                        cols = more;
                        implied.push((c, on));
                    }
                }
            }
            if implied.is_empty() {
                continue;
            }
            let table_cols = &table.eref.expect("a table's RTE names its columns").colnames;
            let (mut tlist, mut names) = (NodeList::nil(), rte.eref.expect("a subquery's RTE names its columns").colnames.clone_in(mcx)?);
            for n in q.targetList.iter().take(have) {
                tlist.lappend(mcx, n)?;
            }
            for (i, &c) in cols.iter().enumerate() {
                tlist.lappend(mcx, Node::mk_target_entry(mcx, c, (have + i + 1) as i16, None, false)?)?;
                names.lappend(mcx, table_cols.nth(c.as_var().unwrap().varattno as usize - 1))?;
            }
            // a junk column is known by its ressortgroupref, never by its number
            for n in q.targetList.iter().skip(have) {
                let e = n.as_target_entry().expect("tlist cell");
                tlist.lappend(mcx, Node::mk(mcx, TargetEntry { resno: e.resno + cols.len() as i16, ..*e })?)?;
            }
            let copy = rewrite_manip::copy_query_node(mcx, q)?;
            // SAFETY: the copy is exclusively ours.
            unsafe { copy.with_mut::<Query, _>(|q| q.targetList = tlist) };
            let sub = copy.as_query().expect("a copied Query");
            let eref = mcx::alloc_leak_in(mcx, Alias { aliasname: rte.eref.and_then(|e| e.aliasname), colnames: names })?;
            // SAFETY: pre-seal Query owned by this planner invocation; the borrow of the RTE is not read past this write.
            unsafe {
                wnode.with_mut::<RangeTblEntry, _>(|r| {
                    r.subquery = Some(sub);
                    r.eref = Some(eref);
                })
            };
            run.root.own_row_quals.extend(implied.into_iter().map(|(c, on)| (w as u32, c, on)));
            break;
        }
    }
    Ok(())
}

/// Each conjunct [`widen`] found becomes a restriction of its subquery, with the join clause's selectivity, and the join
/// clause keeps none: the join's size stays what it was.
pub(crate) fn imply(run: &mut PlannerRun<'_>) -> PgResult<()> {
    for i in 0..run.root.own_row_quals.len() {
        let (w, clause, on) = run.root.own_row_quals[i];
        let Some(rel) = run.root.simple_rel_array[w as usize] else { continue };
        let joins = crate::relnode::pgvec_clone_shallow(run.mcx, &run.root.rel(rel).joininfo);
        let Some(&join) = joins.iter().find(|&&r| types_nodes::equal(*run.root.expr_node(run.root.rinfo(r).clause), clause)) else { continue };
        let none = crate::relnode::relids_empty;
        let level = run.root.rinfo(join).security_level;
        let left = crate::relnode::relids_difference(run.mcx, &run.root.rinfo(join).clause_relids, &run.root.rel(rel).relids);
        let right = crate::relnode::relids_copy(run.mcx, &run.root.rel(rel).relids);
        let sj = crate::joinrels::init_dummy_sjinfo(run, left, right);
        let selec = crate::clausesel::clause_selectivity(run, join, 0, JOIN_INNER, Some(&sj))?;
        let own = crate::initsplan::make_restrictinfo(run, on, true, false, false, false, level, none(), none(), none())?;
        run.root.rinfo_mut(own).norm_selec = selec;
        run.root.rinfo_mut(join).norm_selec = 1.0;
        run.root.rel_mut(rel).baserestrictinfo.push(own);
        let least = run.root.rel(rel).baserestrict_min_security.min(level);
        run.root.rel_mut(rel).baserestrict_min_security = least;
        fires::fire("plan.own_row");
    }
    Ok(())
}
