//! A chain of joins in one pipeline over a build past its memory share: that build spills, its pair pass running the later
//! joins and the top again over the kept rows; the chain's small build stays in memory. Fixtures tests/hashjoin/
//! chain-spill.plan (three hash joins, the largest build in the middle) and chain-nest-spill.plan (the largest build first,
//! then a nested loop over an index with a Memoize, then a hash join), their statements in them. insert-spill.plan and
//! update-resident.plan write the groups of such a chain: before an INSERT the build spills, before an UPDATE it does not.
//! right-numeric-spill.plan sums a numeric column by group over a RIGHT join, whose unmatched rows a drain hands on;
//! drain-chain-spill.plan joins such rows, and the matched ones, to two more tables.
use gravity_lowerv4_it as common;

use gravity_program::ClaimKind;

/// Fixture `name`'s pair passes, by the slot of the build whose partitions each reads, and the slot of the build that scans
/// the relation named `rel`.
fn passes(name: &str, rel: &str) -> (Vec<u8>, u8) {
    let p = common::manifest_dir().join("tests/hashjoin").join(name);
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let oid: u32 = text.lines().find_map(|l| l.strip_prefix("-- rel ")?.split_once(' ').filter(|(_, r)| r.starts_with(rel))?.0.parse().ok()).expect("the relation's line");
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let pairs: Vec<u8> = l.descs.pipelines.iter().filter_map(|p| if let ClaimKind::SpillPartitions { slot } = p.claims { Some(slot) } else { None }).collect();
    let scans = |p: &&gravity_program::Pipeline| usize::try_from(p.driving_site).is_ok_and(|s| l.descs.sites[s].relation == oid);
    let build = l.descs.pipelines.iter().filter(scans).find_map(|p| p.breaker()).expect("the relation's build").slot;
    // each partition's copy of the regions a pair pass consumes holds all of them, a drain's later joins' too
    let regions: Vec<usize> = l.descs.pipelines.iter().filter(|p| matches!(p.claims, ClaimKind::SpillPartitions { .. })).map(|p| p.consumes.len()).collect();
    assert_eq!(copied(&common::pin_ir(&l)), regions, "the regions a partition copies");
    (pairs, build)
}

/// The last argument of each `m7_pair_open` call of `ir`, a constant right before it.
fn copied(ir: &str) -> Vec<usize> {
    let call = |(at, _): (usize, &str)| {
        let v = ir[at..].split(')').next().and_then(|c| c.split(' ').next_back()).expect("its arguments");
        let def = format!("({v} (const i64 ");
        ir[..at].rfind(&def).and_then(|d| ir[d + def.len()..].split(')').next()?.parse().ok()).expect("a constant")
    };
    ir.match_indices("(call_host m7_pair_open ").map(call).collect()
}

fn spills(name: &str, rel: &str) {
    let (pairs, build) = passes(name, rel);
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

#[test]
fn a_build_whose_groups_an_insert_writes_spills() {
    spills("insert-spill.plan", "cs_p ");
}

#[test]
fn a_build_whose_groups_an_update_writes_stays_in_memory() {
    assert_eq!(passes("update-resident.plan", "cs_p ").0, []);
}

#[test]
fn a_build_whose_unmatched_rows_go_into_numeric_sums_spills() {
    spills("right-numeric-spill.plan", "rj_r ");
}

#[test]
fn a_build_whose_unmatched_rows_are_joined_again_spills() {
    spills("drain-chain-spill.plan", "rj_r ");
}
