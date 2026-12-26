//! A sorted GroupAggregate with an ordered-set call streams (`Op::GroupRun`: one group's sorts alive at a time) where
//! its rows feed an INSERT or fill a CTE's store, as it does under the main plan's readers (facts/stream.rs
//! `stream_read`, `cte_read`). The keyed form kept every group's sort open to the end of the group's input.
//! The call is `percentile_disc`: a `percentile_cont` keeps its values as a list and needs no order (`value_listed`).
//! Fixtures tests/stream_insert_cte (their `-- sql:` lines are the statements), from PostgreSQL 18's debug_print_plan
//! with enable_hashagg off: insert.plan (Insert over GroupAggregate over Sort), cte.plan (a CTE Scan of a MATERIALIZED
//! CTE whose plan is that group), insert_cte.plan and insert_cte_limit.plan (an INSERT that reads a CTE of a
//! `percentile_cont` over a cast that may raise, to its end and up to a LIMIT).
use std::fs;
use std::path::PathBuf;

use gravity_decompose::{corpus, decompose_in, Op};
use gravity_program::Arena;
use mcx::MemoryContext;

fn manifest_dir() -> PathBuf {
    std::env::var_os("CARGO_MANIFEST_DIR").map(Into::into).expect("CARGO_MANIFEST_DIR unset: run under cargo test")
}

/// Whether the fixture's group streams.
fn streams(name: &str) -> bool {
    let path = manifest_dir().join("tests/stream_insert_cte").join(format!("{name}.plan"));
    let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let ctx = MemoryContext::new("stream_insert_cte");
    let fx = corpus::load(ctx.mcx(), &text).unwrap_or_else(|e| panic!("{name}: {e}"));
    let arena = Arena::new(1 << 20);
    let g = decompose_in(arena.handle(), fx.stmt, &fx.facts, fx.mcx).unwrap_or_else(|r| panic!("{name}: refused {r}"));
    g.pipelines.iter().any(|p| p.ops.iter().any(|op| matches!(op, Op::GroupRun(_))))
}

#[test]
fn a_percentile_group_feeding_an_insert_streams() {
    assert!(streams("insert"));
}

#[test]
fn a_percentile_group_filling_a_cte_store_streams() {
    assert!(streams("cte"));
}

/// The cast of a later group may raise, and a write runs no second time in PostgreSQL's order: its groups fold ahead only
/// where PostgreSQL reads every one of them.
#[test]
fn a_listed_percentile_of_a_cte_that_an_insert_reads_whole_absorbs_its_sort() {
    assert!(!streams("insert_cte"));
    assert!(streams("insert_cte_limit"));
}
