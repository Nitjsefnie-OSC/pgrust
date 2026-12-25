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
