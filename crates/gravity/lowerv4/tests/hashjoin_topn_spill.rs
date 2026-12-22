//! A hash join whose rows go into a row top (ORDER BY .. LIMIT) spills its build past the grant, as under a full sort:
//! TPC-H tpch-026 (decompose tests/plans, its statement in it), the top over the probe itself.
use gravity_abi::breaker::BreakerKind;
use gravity_lowerv4_it as common;

#[test]
fn a_build_probed_under_a_row_top_spills() {
    let p = common::plans_dir().join("tpch-026.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let breakers: Vec<_> = l.descs.pipelines.iter().filter_map(|p| p.breaker()).collect();
    // a lowered row top is described as a full sort's run: the probe's, and the pair pass's over the spilled partitions
    // (the build's own description says `Partitioned` with or without a pair pass)
    assert_eq!(breakers.iter().filter(|b| b.kind == BreakerKind::Sort).count(), 2, "{breakers:?}");
}
