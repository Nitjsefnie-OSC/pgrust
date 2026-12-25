//! Road `win.running`: a window over functions that need the last row alone keeps no partition. Fixture
//! tests/window/running.plan, from PostgreSQL 18's debug_print_plan (its statement in it): a lag of a column and of a sum
//! over one, row_number() and a running count, all of one window.
use gravity_lowerv4_it as common;

#[test]
fn a_window_over_the_last_row_calls_no_buffer() {
    let p = common::manifest_dir().join("tests/window/running.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    match common::lower_fixture(&text).expect("the fixture decomposes") {
        Ok(l) => assert!(!common::pin_ir(&l).contains("m10_win"), "a window kept its buffer"),
        Err(e) => panic!("refused: {e:?}"),
    }
}

/// A CTE over such a window and an index scan is pulled many rows at a time, though its lag's argument may overflow.
#[test]
fn a_cte_over_a_running_window_is_not_pulled_by_the_row() {
    grown("tests/window/running_cte.plan");
}

/// A CTE over a hash join of a bitmap scan (tests/ctescan/join.plan) is pulled many rows at a time, though its sum may
/// overflow: its hash table is built whole at the first pull whatever the pull asks for.
#[test]
fn a_cte_over_a_hash_join_is_not_pulled_by_the_row() {
    grown("tests/ctescan/join.plan");
}

/// A merge of a CTE's ordered rows and a sorted scan (tests/ctescan/merge.plan) reads the CTE's store in its place: the
/// pipeline that reads the scan's run reads the store too, and no other sort takes the CTE's rows.
#[test]
fn a_merge_over_a_cte_makes_no_run_of_it() {
    use gravity_abi::breaker::BreakerKind::{Materialize, Sort};
    let p = common::manifest_dir().join("tests/ctescan/merge.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let ps = &l.descs.pipelines;
    let slot = |kind, scans: bool| ps.iter().find_map(|p| p.breaker().filter(|b| b.kind == kind && (p.driving_site >= 0) == scans)).expect("a breaker").slot;
    let (store, run) = (slot(Materialize, true), slot(Sort, true));
    let readers = |s: u8| ps.iter().enumerate().filter(|(_, p)| p.consumes.contains(&s) && p.breaker().is_some_and(|b| b.kind == Sort)).map(|(i, _)| i).collect::<Vec<_>>();
    assert_eq!((readers(store).len(), readers(store)), (1, readers(run)), "the sorts that read the CTE's store");
}

/// EXPLAIN ANALYZE of that merge shows every node's rows, which the pull form does not count: the program that counts reads
/// no CTE's store beside the scan's run.
#[test]
fn a_counted_merge_over_a_cte_keeps_its_runs() {
    use gravity_abi::breaker::BreakerKind::{Materialize, Sort};
    let text = std::fs::read_to_string(common::manifest_dir().join("tests/ctescan/merge.plan")).expect("the fixture");
    let opts = gravity_lower::LowerOpts { instrument: true, ..Default::default() };
    let l = common::lower_fixture_opts(&text, opts).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let ps = &l.descs.pipelines;
    let slots = |kind| ps.iter().filter_map(|p| p.breaker()).filter(|b| b.kind == kind).map(|b| b.slot).collect::<Vec<_>>();
    let (stores, runs) = (slots(Materialize), slots(Sort));
    assert!(!ps.iter().any(|p| p.consumes.iter().any(|s| stores.contains(s)) && p.consumes.iter().any(|s| runs.contains(s))));
}

/// A CTE whose own plan ends in a sort (tests/ctescan/merge-sorted-cte.plan) is merged as any arm: its row is no projection's.
#[test]
fn a_merge_takes_a_cte_that_ends_in_a_sort() {
    let p = common::manifest_dir().join("tests/ctescan/merge-sorted-cte.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    if let Err(e) = common::lower_fixture(&text).expect("the fixture decomposes") {
        panic!("refused: {e:?}");
    }
}

fn grown(plan: &str) {
    let p = common::manifest_dir().join(plan);
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    fires::set(true);
    let l = common::lower_fixture(&text).expect("the fixture decomposes");
    let fired = fires::drain();
    fires::set(false);
    let l = l.unwrap_or_else(|e| panic!("refused: {e:?}"));
    assert!(fired.split(',').any(|f| f == "lower.cte.grow") && !common::pin_ir(&l).contains("m10_win"), "{fired}");
}
