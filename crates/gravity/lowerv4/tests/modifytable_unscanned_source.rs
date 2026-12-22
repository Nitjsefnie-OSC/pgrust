//! Writes whose pipeline scans no table (`Source::Const`): a function scan's hands on rows, the planner's dummy relation's
//! does not. Fixtures tests/unscanned/*.plan, from PostgreSQL 18's debug_print_plan (each `-- sql:` line its statement).
use gravity_lowerv4_it as common;

use common::RigCatalog;
use gravity_decompose::corpus;
use gravity_program::Arena;
use mcx::MemoryContext;

/// The fixture's lowering: (target relid, the frozen route as (root, leaf count)), or the refusal's text.
fn lower(id: &str) -> Result<(u32, Option<(u32, usize)>), String> {
    let text = std::fs::read_to_string(common::manifest_dir().join(format!("tests/unscanned/{id}.plan"))).unwrap_or_else(|e| panic!("{id}: {e}"));
    let rig = MemoryContext::new("GravityPlanRig");
    RigCatalog::install_seams();
    let (ctx, arena) = (MemoryContext::new("unscanned fixture"), Arena::new(1 << 20));
    let fx = corpus::load(ctx.mcx(), &text).unwrap_or_else(|e| panic!("fixture: {e}"));
    let graph = gravity_decompose::decompose_in(arena.handle(), fx.stmt, &fx.facts, fx.mcx).map_err(|e| format!("decompose: {e:?}"))?;
    gravity_expr::nodes::func::acl_defer_begin();
    let l = gravity_lowerv4::lower_graph(arena.handle(), rig.mcx(), &graph, &fx.facts, RigCatalog::get(), &mut gravity_lower::Sequential::new(arena.handle()), gravity_lower::LowerOpts::default());
    gravity_expr::nodes::func::acl_defer_end();
    let l = l.map_err(|e| e.what.to_owned())?;
    let w = &l.descs.write;
    Ok((w.target_rel, w.route.as_ref().map(|r| (r.root, r.leaves.len()))))
}

/// `UPDATE t .. FROM unnest(..)` carries no old row, so the host must form the new one over the version it fetches (the
/// target routed as its own one leaf); taken for the dummy relation, it stored NULL in every column SET leaves.
#[test]
fn an_update_driven_by_a_function_scan_fetches_its_old_row() {
    assert_eq!(lower("update-srf"), Ok((25405, Some((25405, 1)))));
}

/// `DELETE .. WHERE a >= NULL AND NOT EXISTS (SELECT 1 FROM cte ..)`: the dummy relation's target list still names the
/// CTE's whole row, which no scan describes.
#[test]
fn a_dummy_relation_keeps_a_row_marks_whole_row() {
    assert_eq!(lower("delete-dummy"), Ok((25405, None)));
}
