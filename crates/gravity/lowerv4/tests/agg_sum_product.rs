//! A hashed group's sum or average of a numeric times an integer takes both factors into the group's record
//! (src/ops/agg/numeric/num_dyn.rs `factors`): no product is made as a numeric. Fixture tests/agg/sum-product.plan, whose
//! statement is in it.
use gravity_lowerv4_it as common;

#[test]
fn a_sum_of_products_takes_its_factors() {
    let p = common::manifest_dir().join("tests/agg/sum-product.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let l = common::lower_fixture(&text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    let ir = common::pin_ir(&l);
    assert!(ir.contains("num_dyn::times") && ir.contains("num_dyn::row"), "the sums are not the record's");
    assert!(!ir.contains("numeric_mul") && !ir.contains("int8_numeric") && !ir.contains("int4_numeric"), "a product is made");
}
