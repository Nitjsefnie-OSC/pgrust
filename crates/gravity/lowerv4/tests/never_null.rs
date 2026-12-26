//! A stored row's column that is never NULL is read back without its null flag (decompose `facts/notnull.rs`, lowerv4
//! `Gx::never_null`). Fixtures tests/never_null/*.plan (their statements in them): counts and row numbers through a sort's
//! run, a stored WITH query and a merge of two sorts.
use gravity_decompose::{corpus, facts::notnull};
use gravity_lowerv4_it as common;

fn text(name: &str) -> String {
    let p = common::manifest_dir().join(format!("tests/never_null/{name}.plan"));
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The columns of the statement's rows that are never NULL.
fn top(name: &str) -> u64 {
    let ctx = mcx::MemoryContext::new("never null");
    let t = text(name);
    let fx = corpus::load(ctx.mcx(), &t).unwrap_or_else(|e| panic!("{name}: {e}"));
    let plan = fx.stmt.planTree.and_then(|n| n.as_plan()).expect("a plan");
    notnull::columns(fx.stmt, &fx.facts, &plan.targetlist)
}

#[test]
fn a_count_and_a_row_number_are_never_null_until_a_node_may_null_them() {
    assert_eq!(top("inner"), 0b110, "through a join, two WITH scans and a window");
    assert_eq!(top("left"), 0b010, "the far side of an outer join");
    assert_eq!(top("runcond"), 0, "a run condition that has ended leaves no number");
    assert_eq!(top("sets"), 0b010, "a grouping set's missing key");
    assert_eq!(top("merge"), 0b010, "in every arm");
}

/// The null flags read in the program of `name`; `outer`: every Var named as one an outer join may have nulled, which is
/// how the plan reads to the lowering without the rule.
fn flags(name: &str, outer: bool) -> usize {
    let mut t = text(name);
    if outer {
        t = t.replace(":varnullingrels (b)", ":varnullingrels (b 1)");
    }
    let l = common::lower_fixture(&t).expect("the fixture decomposes").unwrap_or_else(|e| panic!("{name} refused: {e:?}"));
    let ir = gravity_ir::text::print_program(&l.ir);
    ir.lines().filter(|l| l.contains("(loadz i8 ")).count()
}

#[test]
fn a_stored_column_that_is_never_null_has_no_flag_read() {
    for name in ["inner", "left", "merge"] {
        let (with, without) = (flags(name, false), flags(name, true));
        println!("{name}: {with} byte loads, {without} without the rule");
        assert!(with < without, "{name}: {with} byte loads, {without} without the rule");
    }
    assert_eq!(flags("runcond", false), flags("runcond", true));
}
