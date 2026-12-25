//! A sort's row keeps a text that a hash join's build holds by its address (src/ops/sort/held_text.rs), so that build's slot
//! lives until the sort's rows are read. Fixture tests/hashjoin/update-held-text.plan: an UPDATE by a window over a table
//! joined to a small one, whose text is a sort key; its statement is in it.
use gravity_abi::breaker::BreakerKind;
use gravity_lowerv4_it as common;

#[test]
fn a_build_lives_until_the_rows_that_point_into_it_are_read() {
    let p = common::manifest_dir().join("tests/hashjoin/update-held-text.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let oid: u32 = text.lines().find_map(|l| l.strip_prefix("-- rel ")?.split_once(' ').filter(|(_, r)| r.starts_with("ht_f "))?.0.parse().ok()).expect("the small table's line");
    fires::set(true);
    let l = common::lower_fixture(&text).expect("the fixture decomposes");
    let fired = fires::drain();
    fires::set(false);
    let l = l.unwrap_or_else(|e| panic!("refused: {e:?}"));
    assert!(fired.split(',').any(|f| f == "lower.sort.held_text"), "the text is copied: {fired}");
    let ps = &l.descs.pipelines;
    let of = |rel: u32| ps.iter().position(|p| p.breaker().is_some_and(|b| b.kind == BreakerKind::HashBuild) && usize::try_from(p.driving_site).is_ok_and(|s| l.descs.sites[s].relation == rel));
    let build = of(oid).expect("the small table's build");
    let sort = ps.iter().find_map(|p| p.breaker().filter(|b| b.kind == BreakerKind::Sort)).expect("the window's sort").slot;
    let reader = ps.iter().rposition(|p| p.consumes.contains(&sort)).expect("the sort's reader");
    assert!(ps[build].live_through >= reader as i16, "the build lives through pipeline {}, its texts are read in {reader}", ps[build].live_through);
    assert!(ps.iter().enumerate().all(|(i, p)| i == build || p.live_through < 0), "no other slot is held");
}
