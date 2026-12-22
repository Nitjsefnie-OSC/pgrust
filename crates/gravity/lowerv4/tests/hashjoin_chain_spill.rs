//! A chain of joins in one pipeline over a build past its memory share: that build spills, its pair pass running the later
//! joins and the top again over the kept rows; the chain's small build stays in memory. Fixtures tests/hashjoin/
//! chain-spill.plan (three hash joins, the largest build in the middle) and chain-nest-spill.plan (the largest build first,
//! then a nested loop over an index with a Memoize, then a hash join), their statements in them.
use gravity_lowerv4_it as common;

use gravity_program::ClaimKind;

/// The one pair pass of fixture `name` is over the partitions of the build that scans the relation named `rel`.
fn spills(name: &str, rel: &str) {
    let p = common::manifest_dir().join("tests/hashjoin").join(name);
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let oid: u32 = text.lines().find_map(|l| l.strip_prefix("-- rel ")?.split_once(' ').filter(|(_, r)| r.starts_with(rel))?.0.parse().ok()).expect("the relation's line");
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let pairs: Vec<u8> = l.descs.pipelines.iter().filter_map(|p| if let ClaimKind::SpillPartitions { slot } = p.claims { Some(slot) } else { None }).collect();
    let scans = |p: &&gravity_program::Pipeline| usize::try_from(p.driving_site).is_ok_and(|s| l.descs.sites[s].relation == oid);
    let build = l.descs.pipelines.iter().filter(scans).find_map(|p| p.breaker()).expect("the relation's build").slot;
    assert_eq!(pairs, [build], "one pair pass, over the largest build's partitions");
}

#[test]
fn the_largest_build_of_a_chain_spills() {
    spills("chain-spill.plan", "cs_p ");
}

#[test]
fn a_build_before_a_nested_loop_over_an_index_spills() {
    spills("chain-nest-spill.plan", "cs_r ");
}
