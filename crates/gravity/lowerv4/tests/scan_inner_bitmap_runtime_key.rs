//! A bitmap heap scan re-opened per outer row whose index key is evaluated at run time (`h >= date_trunc(..)`): its bitmap
//! is built at each open, from the evaluated key. The morsel form builds one ahead of every open, where the key has no
//! value, and read every row of the table. Fixture tests/scan/inner-bitmap-runtime-key.plan (its statement in it).
use gravity_lowerv4_it as common;

use gravity_program::SiteKind;

#[test]
fn an_inner_bitmap_with_a_runtime_key_is_built_at_each_open() {
    let p = common::manifest_dir().join("tests/scan/inner-bitmap-runtime-key.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let inner = l.descs.sites.iter().find(|s| s.relation == 30422).expect("the inner's site");
    assert!(matches!(inner.kind, SiteKind::IndexSource { .. }), "the serial source, sought at each open: {:?}", inner.kind);
    assert_eq!(inner.param_slots.to_vec(), [-1], "its key is the host's at the seek");
}
