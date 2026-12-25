//! PostgreSQL 18.7's planner fixes, each rule named by its commit there.
use super::plan_shapes::setup;
use super::*;
use mcx::PgVec;
use types_nodes::primnodes::{Alias, OpExpr, Param, ParamKind, PlaceHolderVar, RangeTblRef, SubLink, SubLinkType};
use types_nodes::Bitmapset;
use types_pathnodes::relids::{relids_add_member, relids_empty, relids_equal, relids_singleton};
use types_pathnodes::run::{init_dummy_sjinfo, PlannerRun};
use types_pathnodes::{
    AppendPath, EmId, EquivalenceClass, EquivalenceMember, JoinDomain, MaterialPath, OuterJoinClauseInfo,
    ParamPathInfo, Path, PathId, PathKey, PathNode, PathTarget, PlannerParamItem, RelId, RelOptInfo, Relids, RinfoId,
    COMPARE_LT, JOIN_LEFT, JOIN_SEMI, RELOPT_BASEREL, RELOPT_OTHER_MEMBER_REL,
};

const ICU: u32 = 12345;

fn set<'m>(mcx: Mcx<'m>, members: &[u32]) -> Relids<'m> {
    members.iter().fold(relids_empty(), |s, &m| relids_add_member(mcx, &s, m))
}

fn bms<'m>(mcx: Mcx<'m>, members: &[i32]) -> Bitmapset<'m> {
    let mut b = Bitmapset::empty();
    members.iter().for_each(|&m| b.add_member(mcx, m).unwrap());
    b
}

fn var<'m>(mcx: Mcx<'m>, varno: i32, attno: i16) -> Node<'m> {
    Node::mk_var(mcx, varno, attno, 23, -1, 0, 0).unwrap()
}

fn param<'m>(mcx: Mcx<'m>, id: i32) -> Node<'m> {
    Node::mk(mcx, Param { paramkind: ParamKind::PARAM_EXEC, paramid: id, paramtype: 23, paramtypmod: -1, ..Default::default() }).unwrap()
}

fn op<'m>(mcx: Mcx<'m>, opno: u32, func: u32, coll: u32, l: Node<'m>, r: Node<'m>) -> Node<'m> {
    let rettype = if opno == 551 { 23 } else { 16 };
    Node::mk(mcx, OpExpr { opno, opfuncid: func, opresulttype: rettype, inputcollid: coll, args: NodeList::make2(mcx, l, r).unwrap(), ..Default::default() }).unwrap()
}

fn eq<'m>(mcx: Mcx<'m>, l: Node<'m>, r: Node<'m>) -> Node<'m> {
    op(mcx, INT4EQ_OP, INT4EQ_PROC, 0, l, r)
}

fn plus<'m>(mcx: Mcx<'m>, l: Node<'m>, r: Node<'m>) -> Node<'m> {
    op(mcx, 551, 177, 0, l, r)
}

fn int<'m>(mcx: Mcx<'m>, v: i32) -> Node<'m> {
    Node::mk_const(mcx, 23, -1, 0, 4, Datum::from_i32(v), false, true).unwrap()
}

fn phv<'m>(mcx: Mcx<'m>, phid: u32, rels: &[i32], phexpr: Node<'m>) -> Node<'m> {
    Node::mk(mcx, PlaceHolderVar { phexpr, phrels: bms(mcx, rels), phnullingrels: Bitmapset::empty(), phid, phlevelsup: 0 }).unwrap()
}

fn rel<'m>(run: &mut PlannerRun<'m>, relid: u32) -> RelId {
    let mcx = run.mcx;
    let mut r = RelOptInfo::new(mcx);
    (r.relid, r.relids, r.reloptkind) = (relid, relids_singleton(mcx, relid), RELOPT_BASEREL);
    let id = run.root.alloc_rel(r);
    while run.root.simple_rel_array.len() <= relid as usize {
        run.root.simple_rel_array.push(None);
    }
    run.root.simple_rel_array[relid as usize] = Some(id);
    run.root.all_baserels = relids_add_member(mcx, &run.root.all_baserels, relid);
    if run.queries.is_empty() {
        run.root.parse = run.intern_query(leak_q(mcx, table_query(mcx, None)));
    }
    while run.root.simple_rte_array.len() <= relid as usize {
        run.root.simple_rte_array.push(types_pathnodes::RangeTblEntryId::Parse { query: run.root.parse, index: 0 });
    }
    run.root.simple_rel_array_size = run.root.simple_rel_array_size.max(relid as i32 + 1);
    id
}

fn rinfo<'m>(run: &mut PlannerRun<'m>, clause: Node<'m>, cloned: bool) -> RinfoId {
    let unset = types_pathnodes::relids::RELIDS_UNSET;
    crate::initsplan::make_restrictinfo(run, clause, false, cloned, false, false, 0, unset, relids_empty(), relids_empty()).unwrap()
}

fn member<'m>(run: &mut PlannerRun<'m>, expr: Node<'m>, relids: &[u32], is_child: bool, parent: Option<EmId>) -> EmId {
    let (em_expr, em_relids) = (run.intern_expr(expr), set(run.mcx, relids));
    run.root.alloc_em(EquivalenceMember { em_expr, em_relids, em_is_const: relids.is_empty(), em_is_child: is_child, em_datatype: 23, em_jdomain: 0, em_parent: parent })
}

fn class<'m>(run: &mut PlannerRun<'m>, relids: &[u32], members: &[EmId]) -> types_pathnodes::EcId {
    let mut ec = EquivalenceClass::new(run.mcx);
    ec.ec_relids = set(run.mcx, relids);
    ec.ec_members.extend(members.iter().copied());
    ec.ec_opfamilies = &[INT4_BTREE_FAM];
    ec.ec_has_const = members.iter().any(|&m| run.root.em(m).em_is_const);
    run.root.alloc_ec(ec)
}

fn path<'m>(run: &PlannerRun<'m>, parent: RelId, disabled: i32, serials: Option<&[u32]>) -> Path<'m> {
    let mcx = run.mcx;
    let param_info = serials.map(|s| {
        mcx::alloc_in(mcx, ParamPathInfo { ppi_req_outer: set(mcx, &[9]), ppi_rows: 1.0, ppi_clauses: PgVec::new_in(mcx), ppi_serials: set(mcx, s) }).unwrap()
    });
    Path {
        type_: types_pathnodes::tag16(NodeTag::T_Path),
        pathtype: types_pathnodes::tag16(NodeTag::T_SeqScan),
        parent,
        pathtarget_id: None,
        param_info,
        parallel_aware: false,
        parallel_safe: true,
        parallel_workers: 0,
        rows: 10.0,
        disabled_nodes: disabled,
        startup_cost: 0.0,
        total_cost: 10.0,
        pathkeys: PgVec::new_in(mcx),
    }
}

fn ids<'m>(mcx: Mcx<'m>, v: &[PathId]) -> PgVec<'m, PathId> {
    let mut p = PgVec::new_in(mcx);
    p.extend(v.iter().copied());
    p
}

// 4c66f17: DISTINCT ON proves nothing where the targetlist holds a set-returning function.
#[test]
fn distinct_on_with_a_set_returning_output_is_not_unique() {
    use types_nodes::parsenodes::SortGroupClause;
    let cx = setup();
    let mcx = cx.mcx();
    let te = Node::mk_target_entry(mcx, var(mcx, 1, 1), 1, Some("k"), false).unwrap();
    // SAFETY: a fresh node of this test.
    unsafe { te.with_mut::<types_nodes::primnodes::TargetEntry, _>(|t| t.ressortgroupref = 1) };
    let key = SortGroupClause { tleSortGroupRef: 1, eqop: INT4EQ_OP, sortop: INT4_LT_OP, reverse_sort: false, nulls_first: false, hashable: true };
    let mut q = Query { targetList: NodeList::make1(mcx, te).unwrap(), distinctClause: NodeList::make1(mcx, Node::mk(mcx, key).unwrap()).unwrap(), ..Query::default() };
    for (on, srfs, unique) in [(true, false, true), (true, true, false), (false, true, true)] {
        (q.hasDistinctOn, q.hasTargetSRFs) = (on, srfs);
        assert_eq!(crate::analyzejoins::query_supports_distinctness(&q), unique);
        assert_eq!(crate::analyzejoins::query_is_distinct_for(&q, &[1], &[INT4EQ_OP]).unwrap(), unique);
    }
}

// ebf82fa: a scan of a table with children is never merged with another scan of it.
#[test]
fn an_inheritance_scan_is_no_self_join_candidate() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    crate::subquery::subquery_planner(&mut run, leak_q(mcx, table_query(mcx, None)), false, 0.0, None).unwrap();
    assert!(crate::analyzejoins::self_join_candidate(&run, 1));
    // SAFETY: this test's own query, planned; no reference into it is live.
    unsafe { run.parse().rtable.nth(0).with_mut::<types_nodes::parsenodes::RangeTblEntry, _>(|r| r.inh = true) };
    assert!(!crate::analyzejoins::self_join_candidate(&run, 1));
}

// 10b2d99: two restrictions match only under one operator.
#[test]
fn a_unique_clause_matches_only_the_same_operator() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let outer = rel(&mut run, 1);
    rel(&mut run, 2);
    let own = eq(mcx, var(mcx, 1, 1), int(mcx, 5));
    let own = rinfo(&mut run, own, false);
    run.root.rel_mut(outer).baserestrictinfo.push(own);
    for (opno, proc, matches) in [(INT4EQ_OP, INT4EQ_PROC, true), (410, 467, false)] {
        let c = op(mcx, opno, proc, 0, var(mcx, 2, 1), int(mcx, 5));
        let c = rinfo(&mut run, c, false);
        assert_eq!(crate::analyzejoins::match_unique_clauses(&mut run, outer, &[c], 2).unwrap(), matches);
    }
}

// 9f25197 (bug #19560): a class member left at one rel by a join removal gives the rel its base clause.
#[test]
fn a_removed_join_leaves_the_base_clause_of_its_class() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let kept = rel(&mut run, 1);
    rel(&mut run, 2);
    let a = member(&mut run, var(mcx, 1, 1), &[1], false, None);
    // a PlaceHolderVar evaluated at the outer join 3 of rels 1 and 2
    let b = member(&mut run, var(mcx, 1, 2), &[1, 2, 3], false, None);
    class(&mut run, &[1, 2, 3], &[a, b]);
    run.root.ec_merging_done = true;
    crate::equivclass::remove_rel_from_eclasses(&mut run, 2, 3).unwrap();
    let quals = &run.root.rel(kept).baserestrictinfo;
    assert_eq!(quals.len(), 1);
    assert!(types_nodes::equal(*run.root.expr_node(run.root.rinfo(quals[0]).clause), eq(mcx, var(mcx, 1, 1), var(mcx, 1, 2))));
}

// dbe6cf5: a Param inside a larger key purges the cache, one that is a key by itself only in logical mode.
#[test]
fn a_param_inside_a_memoize_key_purges_the_cache() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let keys = [plus(mcx, var(mcx, 2, 1), param(mcx, 7)), param(mcx, 8)].map(|e| run.intern_expr(e));
    let plan = NodeList::make2(mcx, plus(mcx, param(mcx, 5), param(mcx, 7)), param(mcx, 8)).unwrap();
    for (binary, kept) in [(true, vec![5, 8]), (false, vec![5])] {
        let got = crate::createplan::memoize_keyparamids(&run, &keys, &plan, binary).unwrap();
        assert_eq!(got.iter().collect::<Vec<_>>(), kept);
    }
}

// 2bcf2fa: only an upper level's Params become keys of their own.
#[test]
fn a_memoize_key_param_is_an_upper_levels() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let item = run.intern_expr(var(mcx, 1, 1));
    let item = run.root.alloc_planner_param_item(PlannerParamItem { item, paramId: 7 });
    run.root.plan_params.push(item);
    run.push_root().unwrap();
    let key = plus(mcx, param(mcx, 9), plus(mcx, param(mcx, 7), param(mcx, 7)));
    let key = run.intern_expr(key);
    let got = crate::joinpath::outer_level_params(&run, &[key]).unwrap();
    assert_eq!(got.iter().map(|p| p.as_param().unwrap().paramid).collect::<Vec<_>>(), [7]);
}

fn text_eq<'m>(mcx: Mcx<'m>) -> Node<'m> {
    let v = |varno| Node::mk_var(mcx, varno, 1, 25, -1, ICU, 0).unwrap();
    op(mcx, TEXTEQ_OP, 67, 950, v(1), v(2))
}

// 9dd0275: a cache key compares under its clause's collation.
#[test]
fn a_memoize_key_takes_the_clauses_collation() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let (outer, inner) = (rel(&mut run, 1), rel(&mut run, 2));
    let clause = rinfo(&mut run, text_eq(mcx), false);
    run.root.rinfo_mut(clause).left_hasheqoperator = TEXTEQ_OP;
    let mut p = path(&run, inner, 0, Some(&[]));
    p.param_info.as_mut().unwrap().ppi_clauses.push(clause);
    let p = run.root.alloc_path(PathNode::Path(p));
    let (keys, ..) = crate::joinpath::paraminfo_get_equal_hashops(&mut run, p, outer, inner, &[]).unwrap().unwrap();
    assert_eq!(crate::pathkeys::expr_collation(*run.root.expr_node(keys[0])), 950);
}

// 1ac292c: a semijoin's RHS is made unique under the join's collation.
#[test]
fn a_semijoin_groups_its_rhs_by_the_joins_collation() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let mut sj = init_dummy_sjinfo(&run, set(mcx, &[1]), set(mcx, &[2]));
    sj.jointype = JOIN_SEMI;
    crate::initsplan::compute_semijoin_info(&mut run, &mut sj, Some(text_eq(mcx))).unwrap();
    assert_eq!(crate::pathkeys::expr_collation(*run.root.expr_node(sj.semi_rhs_exprs[0])), 950);
}

// 01a9e57: a qual over a rel that laterally references the appendrel is no use to its children.
#[test]
fn an_appendrel_child_skips_quals_over_lateral_referencers() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let parent = rel(&mut run, 1);
    let qual = rinfo(&mut run, eq(mcx, var(mcx, 1, 1), var(mcx, 2, 1)), false);
    assert!(crate::allpaths::join_qual_of_use_to_children(&run, parent, qual));
    run.root.rel_mut(parent).lateral_referencers = set(mcx, &[2]);
    assert!(!crate::allpaths::join_qual_of_use_to_children(&run, parent, qual));
}

// 718f281: an Append that is its one child counts the child's disabled nodes.
#[test]
fn a_single_child_append_keeps_the_childs_disabled_nodes() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let r = rel(&mut run, 1);
    let child = run.root.alloc_path(PathNode::Path(path(&run, r, 1, None)));
    let id = crate::pathnode::create_append_path(&mut run, r, ids(mcx, &[child]), ids(mcx, &[]), PgVec::new_in(mcx), &relids_empty(), 0, false, -1.0).unwrap();
    assert_eq!(run.root.path(id).base().disabled_nodes, 1);
}

// 77c4a90: a wrapper enforces what the path under it does, an Append what all its children do.
#[test]
fn a_wrapper_path_enforces_its_subpaths_clauses() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let r = rel(&mut run, 1);
    let kids = [&[7u32, 8][..], &[8]].map(|s| run.root.alloc_path(PathNode::Path(path(&run, r, 0, Some(s)))));
    let append = AppendPath { path: path(&run, r, 0, Some(&[7, 8])), subpaths: ids(mcx, &kids), first_partial_path: 2, limit_tuples: -1.0 };
    let append = run.root.alloc_path(PathNode::AppendPath(append));
    let material = MaterialPath { path: path(&run, r, 0, Some(&[7, 8])), subpath: Some(append) };
    let material = run.root.alloc_path(PathNode::MaterialPath(material));
    let got = crate::pathnode::get_param_path_clause_serials(&run, material);
    assert!(relids_equal(&got, &set(mcx, &[8])));
}

// 707b373: a lateral reference in an appendrel child's targetlist is no output of the child's subquery.
#[test]
fn a_subquery_column_is_not_another_rels_var() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let r = rel(&mut run, 2);
    let mut target = PathTarget::new(mcx);
    target.exprs.push(run.intern_expr(var(mcx, 5, 1)));
    run.root.rel_mut(r).pathtarget_id = Some(run.root.alloc_pathtarget(target));
    let column = types_pathnodes::run::SubTle { expr: var(mcx, 1, 1), resno: 1, sortgroupref: 0 };
    assert!(crate::pathkeys::find_var_for_subquery_tle(&run, r, &column).unwrap().is_none());
    let own = run.intern_expr(var(mcx, 2, 1));
    run.root.rel_reltarget_mut(r).exprs.push(own);
    let found = crate::pathkeys::find_var_for_subquery_tle(&run, r, &column).unwrap().unwrap();
    assert_eq!(found.as_var().unwrap().varno, 2);
}

// 5fb5bef: a parent member's PlaceHolderVar equals its child copy, but the child cannot compute it.
#[test]
fn a_child_sort_takes_no_parent_member() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let em = member(&mut run, plus(mcx, phv(mcx, 1, &[1], var(mcx, 1, 1)), int(mcx, 1)), &[1], false, None);
    let ec = class(&mut run, &[1], &[em]);
    let te = Node::mk_target_entry(mcx, phv(mcx, 1, &[2], var(mcx, 2, 1)), 1, None, false).unwrap();
    let tlist = NodeList::make1(mcx, te).unwrap();
    for (r, found) in [(2, None), (1, Some(em))] {
        let relids = set(mcx, &[r]);
        assert_eq!(crate::createplan::find_computable_ec_member_tlist(&run, ec, &tlist, &relids).unwrap(), found);
    }
}

// f6642a9: a sort column added to a scan or join reads its lateral references as nestloop Params.
#[test]
fn an_added_sort_column_takes_nestloop_params() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    rel(&mut run, 1);
    rel(&mut run, 3);
    let held = phv(mcx, 1, &[1], plus(mcx, var(mcx, 1, 1), var(mcx, 3, 1)));
    crate::placeholder::find_placeholder_info(&mut run, held.as_place_holder_var().unwrap()).unwrap();
    run.root.curOuterRels = set(mcx, &[3]);
    let em = member(&mut run, plus(mcx, held, int(mcx, 1)), &[1], false, None);
    let ec = class(&mut run, &[1], &[em]);
    let key = PathKey { pk_eclass: Some(ec), pk_opfamily: INT4_BTREE_FAM, pk_cmptype: COMPARE_LT, pk_nulls_first: false };
    let tlist = NodeList::make1(mcx, Node::mk_target_entry(mcx, held, 1, None, false).unwrap()).unwrap();
    let (_, cols) = crate::createplan::prepare_sort_from_pathkeys(&mut run, None, &tlist, &[key], &relids_empty(), None, true).unwrap();
    let added = cols.tlist.nth(1).as_target_entry().unwrap().expr;
    assert!(!vars::pull_varnos(mcx, added).unwrap().is_member(3), "rel 3's column is a Param");
    assert_eq!(run.root.curOuterParams.len(), 1);
}

// 27a53c8: an outer join clause's clone stays as it is, and costs no selectivity.
#[test]
fn a_cloned_outer_join_clause_is_not_made_true() {
    for cloned in [true, false] {
        let cx = setup();
        let mcx = cx.mcx();
        let mut run = PlannerRun::new(mcx);
        rel(&mut run, 1);
        let inner = rel(&mut run, 2);
        run.root.join_domains.push(JoinDomain { jd_relids: set(mcx, &[2]) });
        let (a, five) = (member(&mut run, var(mcx, 1, 1), &[1], false, None), member(&mut run, int(mcx, 5), &[], false, None));
        class(&mut run, &[1], &[a, five]);
        let clause = rinfo(&mut run, eq(mcx, var(mcx, 1, 1), var(mcx, 2, 1)), cloned);
        run.root.rinfo_mut(clause).mergeopfamilies = &[INT4_BTREE_FAM];
        let mut sjinfo = init_dummy_sjinfo(&run, set(mcx, &[1]), set(mcx, &[2]));
        sjinfo.jointype = JOIN_LEFT;
        run.root.left_join_clauses.push(OuterJoinClauseInfo { rinfo: clause, sjinfo });
        crate::equivclass::reconsider_outer_join_clauses(&mut run).unwrap();
        let back = run.root.rel(inner).joininfo[0];
        assert_eq!(run.root.expr_node(run.root.rinfo(back).clause).as_op_expr().is_some(), cloned);
        if cloned {
            let s = crate::clausesel::clause_selectivity(&mut run, back, 0, types_nodes::JoinType::JOIN_INNER as u32, None).unwrap();
            assert_eq!(s, 1.0);
        }
    }
}

// b7866c9: a child member's clause is over the child, not over the rels its expression references laterally.
#[test]
fn a_child_clause_leaves_out_lateral_relids() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let (parent, child) = (rel(&mut run, 1), rel(&mut run, 2));
    rel(&mut run, 3);
    rel(&mut run, 4);
    let c = run.root.rel_mut(child);
    (c.reloptkind, c.parent, c.top_parent, c.top_parent_relids) = (RELOPT_OTHER_MEMBER_REL, Some(parent), Some(parent), set(mcx, &[1]));
    let own = member(&mut run, var(mcx, 1, 1), &[1], false, None);
    let other = member(&mut run, var(mcx, 3, 1), &[3], false, None);
    let lateral = member(&mut run, var(mcx, 4, 1), &[2], true, Some(own));
    let ec = class(&mut run, &[1, 3], &[own, other]);
    run.root.ec_merging_done = true;
    let kids = &mut run.root.ec_mut(ec).ec_childmembers;
    (0..3).for_each(|_| kids.push(PgVec::new_in(mcx)));
    kids[2].push(lateral);
    for r in [1usize, 3] {
        let id = run.root.simple_rel_array[r].unwrap();
        run.root.rel_mut(id).eclass_indexes = set(mcx, &[ec.0]);
    }
    let (join, outer) = (set(mcx, &[2, 3]), set(mcx, &[3]));
    let clauses = crate::equivclass::generate_join_implied_equalities(&mut run, &join, &outer, child, None).unwrap();
    assert_eq!(clauses.len(), 1);
    assert!(relids_equal(&run.root.rinfo(clauses[0]).clause_relids, &join));
    assert_eq!(run.root.rinfo(clauses[0]).num_base_rels, 2);
}

// e0f5f79, e84fb3f: a nestloop's outer rels include the child rels' parents and the outer joins already computed.
#[test]
fn a_nestloops_outer_rels_name_parents_and_computed_joins() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let child = rel(&mut run, 5);
    run.root.rel_mut(child).top_parent_relids = set(mcx, &[2]);
    run.root.outer_join_rels = set(mcx, &[8, 9]);
    run.root.curOuterRels = set(mcx, &[1, 9]);
    let got = crate::createplan::nestloop_required_outer(&run, &set(mcx, &[5]));
    assert!(relids_equal(&got, &set(mcx, &[2, 5, 9])));
}

// cbec572: no join holding a part of the outer join whose output it needs laterally.
// 7432ecb: nor one needing a rel that itself laterally references the join.
#[test]
fn a_join_whose_lateral_source_cannot_be_outside_is_illegal() {
    let cx = setup();
    let mcx = cx.mcx();
    let legal = |oj: bool, needs: u32| {
        let mut run = PlannerRun::new(mcx);
        run.root.hasLateralRTEs = true;
        let (r1, r3, r4) = (rel(&mut run, 1), rel(&mut run, 3), rel(&mut run, 4));
        rel(&mut run, 2);
        run.root.rel_mut(r4).lateral_relids = set(mcx, &[needs]);
        run.root.rel_mut(r3).lateral_relids = set(mcx, &[1]);
        run.root.initial_rels.extend([r1, r3, r4]);
        if oj {
            run.root.outer_join_rels = set(mcx, &[9]);
            let mut sj = init_dummy_sjinfo(&run, set(mcx, &[1]), set(mcx, &[2]));
            (sj.jointype, sj.ojrelid) = (JOIN_LEFT, 9);
            run.root.join_info_list.push(sj);
        }
        crate::joinrels::join_is_legal(&mut run, r1, r4, &set(mcx, &[1, 4])).unwrap().is_some()
    };
    assert!(legal(false, 5), "rel 5 can still come from outside");
    assert!(!legal(true, 9), "outer join 9 takes rel 1");
    assert!(!legal(false, 3), "rel 3 needs rel 1");
}

// d7938ff: strictness for a rel the clause reaches only inside a PlaceHolderVar commutes no outer joins.
#[test]
fn a_placeholders_lateral_rel_commutes_no_outer_join() {
    let cx = setup();
    let mcx = cx.mcx();
    let commutes = |inner: Node<'_>| {
        let mut run = PlannerRun::new(mcx);
        (1..=3).for_each(|r| drop(rel(&mut run, r)));
        let mut lower = init_dummy_sjinfo(&run, set(mcx, &[1]), set(mcx, &[2]));
        (lower.jointype, lower.ojrelid, lower.lhs_strict) = (JOIN_LEFT, 5, true);
        run.root.join_info_list.push(lower);
        // SAFETY: `inner` lives in this test's context, as `run` does.
        let inner: Node<'_> = unsafe { core::mem::transmute(inner) };
        if let Some(p) = inner.as_place_holder_var() {
            crate::placeholder::find_placeholder_info(&mut run, p).unwrap();
        }
        let on = eq(mcx, var(mcx, 3, 1), inner);
        let sj = crate::initsplan::make_outerjoininfo(&mut run, &set(mcx, &[1, 2, 5]), &set(mcx, &[3]), &relids_empty(), JOIN_LEFT, 6, Some(on)).unwrap();
        types_pathnodes::relids::relids_is_member(5, &sj.commute_below_l)
    };
    assert!(commutes(var(mcx, 2, 1)));
    assert!(!commutes(phv(mcx, 1, &[3], var(mcx, 2, 1))));
}

// 64fb20a: an antijoin made from a sublink has a relid and a join RTE.
#[test]
fn a_not_exists_antijoin_has_a_relid() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    let outer = Node::mk_var(mcx, 1, 1, 23, -1, 0, 1).unwrap();
    let mut sub = table_query(mcx, Some(eq(mcx, var(mcx, 1, 1), outer)));
    sub.commandType = CmdType::CMD_SELECT;
    let exists = SubLink { subLinkType: SubLinkType::EXISTS_SUBLINK, subLinkId: 0, testexpr: None, operName: NodeList::nil(), subselect: Node::mk(mcx, sub).unwrap(), location: -1 };
    let not = clauses::make_notclause(mcx, Node::mk(mcx, exists).unwrap()).unwrap();
    let mut q = table_query(mcx, Some(not));
    q.hasSubLinks = true;
    crate::subselect::pull_up_sublinks(&mut run, &mut q).unwrap();
    let join = q.jointree.unwrap().fromlist.nth(0);
    let join = join.as_from_expr().map_or(join, |f| f.fromlist.nth(0)).as_join_expr().expect("an antijoin");
    assert_eq!((join.jointype, join.rtindex), (types_nodes::JoinType::JOIN_ANTI, 3));
    let rte = q.rtable.nth(2).as_range_tbl_entry().unwrap();
    assert_eq!((rte.rtekind, rte.jointype), (RTEKind::RTE_JOIN, types_nodes::JoinType::JOIN_ANTI));
}

fn join_query<'m>(mcx: Mcx<'m>, alias: Node<'m>, quals: Option<Node<'m>>) -> Query<'m> {
    let mut rte = types_nodes::parsenodes::RangeTblEntry { rtekind: RTEKind::RTE_JOIN, ..Default::default() };
    let names = NodeList::make1(mcx, Node::mk_string(mcx, "x").unwrap()).unwrap();
    rte.eref = Some(alloc_leak_in(mcx, Alias { aliasname: Some("j"), colnames: names }).unwrap());
    rte.joinaliasvars = NodeList::make1(mcx, alias).unwrap();
    let mut q = table_query(mcx, None);
    q.rtable.lappend(mcx, Node::mk(mcx, rte).unwrap()).unwrap();
    q.jointree = Some(alloc_leak_in(mcx, FromExpr { fromlist: q.jointree.unwrap().fromlist.clone_in(mcx).unwrap(), quals }).unwrap());
    q
}

// d8a311e: a LATERAL subquery's quals show the lateral references their join aliases stand for.
#[test]
fn a_lateral_subquerys_quals_are_flattened_before_the_recheck() {
    let cx = setup();
    let mcx = cx.mcx();
    for lateral in [true, false] {
        let mut run = PlannerRun::new(mcx);
        let outer = Node::mk_var(mcx, 7, 1, 23, -1, 0, 1).unwrap();
        let mut q = join_query(mcx, outer, Some(eq(mcx, var(mcx, 2, 1), int(mcx, 1))));
        crate::prepjointree::flatten_subquery_join_aliases(&mut run, &mut q, lateral).unwrap();
        let up = vars::pull_varnos_of_level(mcx, q.jointree.unwrap().quals.unwrap(), 1).unwrap();
        assert_eq!(up.is_member(7), lateral);
    }
}

// 17b45ab: a RESULT rel stays where a PlaceHolderVar at some siblings holds one of its own.
#[test]
fn a_nested_placeholder_keeps_its_result_rel() {
    let cx = setup();
    let mcx = cx.mcx();
    let mut run = PlannerRun::new(mcx);
    run.glob.last_ph_id = 2;
    let mut from = NodeList::nil();
    for r in 1..=3 {
        from.lappend(mcx, Node::mk(mcx, RangeTblRef { rtindex: r }).unwrap()).unwrap();
    }
    let from = Node::mk(mcx, FromExpr { fromlist: from, quals: None }).unwrap();
    let base = bms(mcx, &[1, 2, 3]);
    for (at, needed) in [(&[2][..], true), (&[2, 3], false)] {
        let te = Node::mk_target_entry(mcx, phv(mcx, 2, at, phv(mcx, 1, &[1], int(mcx, 1))), 1, None, false).unwrap();
        let mut q = table_query(mcx, None);
        q.targetList = NodeList::make1(mcx, te).unwrap();
        (0..2).for_each(|_| q.rtable.lappend(mcx, q.rtable.nth(0)).unwrap());
        assert_eq!(crate::prepjointree::find_dependent_phvs_in_jointree(&run, &q, from, 1, Some(&base)).unwrap(), needed);
    }
}

