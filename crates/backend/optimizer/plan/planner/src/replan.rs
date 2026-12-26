//! Re-plan and retry: a plan Gravity refuses is planned again under other planner settings, and the cheapest plan it
//! admits is the statement's. At the planner's one entry, so every road that plans takes it (the simple and extended
//! protocols, EXECUTE, SPI, EXPLAIN, a cursor, CREATE TABLE AS), a write as well as a read: nothing has run yet, and any
//! plan of a query is an answer PostgreSQL could give (the order of rows without an ORDER BY is the plan's, there too).

use mcx::Mcx;
use types_error::PgResult;
use types_nodes::parsenodes::{Query, RTEKind};
use types_nodes::plannodes::PlannedStmt;
use types_portal::ParamListHandle;

/// The settings the other plans are made under: `(defaults, settings)`, `defaults` first turning every plan-method switch
/// back on that the session turned off (`METHODS`). Each steers the planner away from a node family (or two) whose shapes
/// the lowering may refuse.
const SETTINGS: &[(bool, &[(&str, &str)])] = &[
    (false, &[("enable_material", "off")]),
    (false, &[("enable_memoize", "off")]),
    (false, &[("enable_hashjoin", "off")]),
    (false, &[("enable_mergejoin", "off")]),
    (false, &[("enable_nestloop", "off")]),
    (false, &[("enable_hashagg", "off")]),
    (false, &[("max_parallel_workers_per_gather", "0")]),
    (false, &[("enable_material", "off"), ("enable_memoize", "off")]),
    (false, &[("enable_indexscan", "off"), ("enable_indexonlyscan", "off"), ("enable_bitmapscan", "off")]),
    (true, &[]),
    (true, &[("enable_hashagg", "off")]),
    (true, &[("enable_material", "off"), ("enable_memoize", "off")]),
    (true, &[("enable_nestloop", "off")]),
    (true, &[("enable_mergejoin", "off")]),
];

/// The plan-method switches a `defaults` entry turns back on.
const METHODS: &[&str] = &[
    "enable_seqscan",
    "enable_indexscan",
    "enable_indexonlyscan",
    "enable_bitmapscan",
    "enable_tidscan",
    "enable_sort",
    "enable_incremental_sort",
    "enable_hashagg",
    "enable_material",
    "enable_memoize",
    "enable_nestloop",
    "enable_mergejoin",
    "enable_hashjoin",
];

/// Whether another plan of `q` could differ in what the lowering refuses: a query over one relation with no grouping,
/// window, set operation, subquery or CTE is planned once and pays nothing here.
fn may_differ(q: &Query<'_>) -> bool {
    let subquery = q.rtable.iter().any(|r| r.as_range_tbl_entry().is_some_and(|r| r.rtekind == RTEKind::RTE_SUBQUERY));
    q.rtable.len() > 1 || subquery || q.hasWindowFuncs || q.hasSubLinks || q.setOperations.is_some() || !q.groupClause.is_nil() || !q.cteList.is_nil()
}

fn cost(p: &PlannedStmt<'_>) -> f64 {
    p.planTree.and_then(|t| t.as_plan().map(|p| p.total_cost)).unwrap_or(f64::INFINITY)
}

/// The planner's entry (`planner_seams::planner`).
pub(crate) fn plan<'mcx>(mcx: Mcx<'mcx>, parse: &'mcx mut Query<'mcx>, query_string: &str, cursor_options: i32, bound_params: ParamListHandle) -> PgResult<PlannedStmt<'mcx>> {
    // the planner scribbles on its Query: the copy other plans are made from is taken first
    let spare = if gravity_entry_seams::plan_refused::is_installed() && may_differ(parse) { Some(copyfuncs::copy_query(mcx, parse)?) } else { None };
    let first = crate::planner(mcx, parse, query_string, cursor_options, bound_params)?;
    match spare {
        Some(q) if gravity_entry_seams::plan_refused::call(&first, bound_params)? => again(mcx, &q, first, query_string, cursor_options, bound_params),
        _ => Ok(first),
    }
}

/// The cheapest admitted plan of `q` under `SETTINGS`; `first`, the refused plan, when none is admitted, so the statement
/// ends in its first refusal.
#[cold]
#[inline(never)]
fn again<'mcx>(mcx: Mcx<'mcx>, q: &Query<'mcx>, first: PlannedStmt<'mcx>, query_string: &str, cursor_options: i32, bound_params: ParamListHandle) -> PgResult<PlannedStmt<'mcx>> {
    let mut plans = Vec::with_capacity(SETTINGS.len()); // alloc: Cold
    for set in SETTINGS {
        let input = mcx::leak_in(mcx::alloc_in(mcx, copyfuncs::copy_query(mcx, q)?)?);
        let nest = guc::NewGUCNestLevel();
        let entered = (|| -> PgResult<()> {
            let on = METHODS.iter().filter(|_| set.0).map(|&n| (n, "on"));
            for (name, value) in on.chain(set.1.iter().copied()) {
                guc::set_config_option(name, Some(value), types_guc::PGC_USERSET, types_guc::PGC_S_SESSION, guc::GUC_ACTION_SAVE, true, types_error::ERROR, false)?;
            }
            Ok(())
        })();
        let planned = entered.and_then(|()| crate::standard_planner(mcx, input, query_string, cursor_options, bound_params));
        guc::AtEOXact_GUC(false, nest);
        plans.push((planned?, set));
    }
    plans.sort_by(|a, b| cost(&a.0).total_cmp(&cost(&b.0)));
    // a setting that changed nothing gives a refused plan again: the same cost, not asked twice
    let mut refused = vec![cost(&first)]; // alloc: Cold
    for (plan, set) in plans {
        if refused.contains(&cost(&plan)) {
            continue;
        }
        if gravity_entry_seams::plan_refused::call(&plan, bound_params)? {
            refused.push(cost(&plan));
            continue;
        }
        let mut named: Vec<String> = set.1.iter().map(|(n, v)| format!("{n}={v}")).collect(); // alloc: Cold
        if set.0 {
            named.insert(0, "plan methods at their defaults".to_string()); // alloc: Cold
        }
        gravity_entry_seams::note_replanned::call(&named.join(" "));
        backend_status_seams::pgstat_report_plan_id::call(plan.planId, false);
        return Ok(plan);
    }
    Ok(first)
}
