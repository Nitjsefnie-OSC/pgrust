//! A row that the filter above a whole-partition window drops is handed to the window's object with the mark that no
//! reader asks for it (`abi::REC_UNREAD`). Fixture tests/window/unread-row.plan (its statement in it):
//! `max(v) OVER (PARTITION BY k) - v` under a filter on a boolean input column.
use gravity_lowerv4_it as common;

/// The comparisons with "not below" in the statement's programs: a program that marks such rows asks it of `v` once more.
fn floors(text: &str, instrument: bool) -> usize {
    let opts = gravity_lower::LowerOpts { instrument, ..Default::default() };
    let l = common::lower_fixture_opts(text, opts).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    common::pin_ir(&l).matches("icmp sge").count()
}

#[test]
fn a_dropped_row_is_marked_where_its_projection_cannot_raise() {
    let p = common::manifest_dir().join("tests/window/unread-row.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    // min(v) - v may overflow at a dropped row, where PostgreSQL raises
    let min = text.replace(":winfnoid 2115", ":winfnoid 2131");
    assert_eq!(floors(&text, false), floors(&min, false) + 1);
    // EXPLAIN ANALYZE counts the rows the window hands on
    assert_eq!(floors(&text, true), floors(&min, true));
}
