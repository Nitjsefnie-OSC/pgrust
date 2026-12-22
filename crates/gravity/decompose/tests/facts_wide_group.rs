//! A sorted GroupAggregate by more than eight keys whose Sort goes on past them (PostgreSQL presorts the argument of a
//! DISTINCT aggregate): the group reads its directions past the eighth key from the Sort's leading keys (absorb.rs
//! `wide_sort`), and the extra key refuses nothing. Fixture tests/wide_group/distinct.plan, from PostgreSQL 18's
//! debug_print_plan (its `-- sql:` line is the statement).
use std::path::PathBuf;

use gravity_decompose::{corpus, decompose_in};
use gravity_program::Arena;
use mcx::MemoryContext;

#[test]
fn a_nine_key_group_with_a_presorted_distinct_is_expressible() {
    let dir: PathBuf = std::env::var_os("CARGO_MANIFEST_DIR").map(Into::into).expect("CARGO_MANIFEST_DIR unset: run under cargo test");
    let text = std::fs::read_to_string(dir.join("tests/wide_group/distinct.plan")).unwrap();
    let ctx = MemoryContext::new("wide_group");
    let fx = corpus::load(ctx.mcx(), &text).unwrap();
    let arena = Arena::new(1 << 20);
    if let Err(r) = decompose_in(arena.handle(), fx.stmt, &fx.facts, fx.mcx) {
        panic!("refused {r}");
    };
}
