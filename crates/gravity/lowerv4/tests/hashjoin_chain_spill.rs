//! A chain of three hash joins in one pipeline, the largest build in the middle: that build spills, its pair pass running
//! the later join and the top again over the kept rows; the last join's small build stays in memory. Fixture
//! tests/hashjoin/chain-spill.plan (its statement in it).
use gravity_lowerv4_it as common;

use gravity_program::ClaimKind;

#[test]
fn the_largest_build_of_a_chain_spills() {
    let p = common::manifest_dir().join("tests/hashjoin/chain-spill.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let pairs: Vec<u8> = l.descs.pipelines.iter().filter_map(|p| if let ClaimKind::SpillPartitions { slot } = p.claims { Some(slot) } else { None }).collect();
    let build = |rel: u32| {
        let scans = |p: &&gravity_program::Pipeline| usize::try_from(p.driving_site).is_ok_and(|s| l.descs.sites[s].relation == rel);
        l.descs.pipelines.iter().filter(scans).find_map(|p| p.breaker()).expect("the relation's build").slot
    };
    assert_eq!(pairs, [build(22494)], "one pair pass, over the largest build's partitions");
}
