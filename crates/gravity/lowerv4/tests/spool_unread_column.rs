//! A nested loop's kept Seq Scan inner is spooled: the spool takes no column the planner's `cb_scan_cols` left out of the
//! scan. Fixture tests/spool/window-inner-unread.plan (its statement in it): the Subquery Scan above the join hides who
//! reads the inner's target list, `pj.name` and `pj.seen` are in it and read by nobody.
use gravity_lowerv4_it as common;

#[test]
fn a_spool_asks_for_no_column_its_scan_does_not_carry() {
    let p = common::manifest_dir().join("tests/spool/window-inner-unread.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    if let Err(e) = common::lower_fixture(&text).expect("the fixture decomposes") {
        panic!("refused: {e:?}");
    }
}
