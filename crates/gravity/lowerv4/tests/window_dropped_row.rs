//! D1234: a window's projection that may raise is evaluated on the rows its run condition drops too, before the kept rows'
//! own projection. Fixture tests/window/dropped-row.plan, from PostgreSQL 18's debug_print_plan (its statement in it).
use gravity_lowerv4_it as common;

/// `a / b` may raise and `c = 'q'` decodes `c` through the row's memo: what the drop edge decoded reached the kept row's
/// projection, and the IR did not verify.
#[test]
fn a_kept_row_reads_nothing_the_drop_edge_decoded() {
    let p = common::manifest_dir().join("tests/window/dropped-row.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    if let Err(e) = common::lower_fixture(&text).expect("the fixture decomposes") {
        panic!("refused: {e:?}");
    }
}
