//! A call a pool thread cannot run (hir.rs `pool_unsafe_site`) keeps its pipeline on the leader where the pipeline's source
//! is wide by claims of its own: a merge join cut over its inputs' keys (`merge.cosplit`), a CTE's reader (`cte.claims`).
//! Seen as `record type has not been registered`: a pool thread printed a row type only the leader's cache holds. Fixtures
//! tests/poolcall, from this engine's debug_print_plan (their statements in them), whose call is parallel restricted.
use gravity_lowerv4_it as common;

/// The road fired, and whether the pipeline with the fixture's call is wide, with `funcid` in the call's place.
fn wide(plan: &str, road: &str, funcid: &str) -> bool {
    let p = common::manifest_dir().join("tests/poolcall").join(plan);
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    assert_eq!(text.matches(":funcid 1937").count(), 1, "{plan}: one call");
    fires::set(true);
    let l = common::lower_fixture(&text.replace(":funcid 1937", funcid)).expect("the fixture decomposes");
    let fired = fires::drain();
    fires::set(false);
    let l = l.unwrap_or_else(|e| panic!("{plan} refused: {e:?}"));
    assert!(fired.split(',').any(|f| f == road), "{plan}: {road} among {fired}");
    let ps = &l.descs.pipelines;
    // the fold: the last pipeline but the emit of its groups
    ps.iter().rfind(|p| p.breaker().is_some_and(|b| matches!(b.kind, gravity_abi::breaker::BreakerKind::PlainAgg | gravity_abi::breaker::BreakerKind::HashAgg))).expect("a fold").is_eligible()
}

#[test]
fn a_call_the_pool_cannot_run_keeps_a_wide_reader_on_the_leader() {
    for (plan, road) in [("merge.plan", "lower.merge.cosplit"), ("cte.plan", "lower.cte.claims")] {
        assert!(wide(plan, road, ":funcid 1397"), "{plan}: abs runs on the pool");
        assert!(!wide(plan, road, ":funcid 1937"), "{plan}: a restricted call does not");
    }
}
