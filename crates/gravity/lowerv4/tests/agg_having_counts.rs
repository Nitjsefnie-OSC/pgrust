//! EXPLAIN ANALYZE counts the groups a HAVING removed (`Ctr::Filtered1`): an instrumented lowering keeps no HAVING floor
//! (ops/sort/topn/strategies/twopass_having.rs `find`), so every group reaches the filter that counts it.
//! Fixture tests/agg/having-limit.plan (its statement in it): `HAVING sum(i) > K` under a LIMIT.

use gravity_lowerv4_it as common;

/// lowerv4 `Ctr::Filtered1`.
const FILTERED1: u8 = 2;

#[test]
fn an_instrumented_having_drops_no_group_before_its_filter() {
    let p = common::manifest_dir().join("tests/agg/having-limit.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let floors = |instrument: bool| {
        let opts = gravity_lower::LowerOpts { instrument, ..Default::default() };
        let l = common::lower_fixture_opts(&text, opts).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
        (l.l.descs.pipelines.iter().filter(|p| p.owner.is_some_and(|o| o.runs_floor_of().is_some())).count(), l.l.descs.instr.contains(&(1, FILTERED1)))
    };
    assert_eq!((floors(false).0, floors(true)), (1, (0, true)));
}
