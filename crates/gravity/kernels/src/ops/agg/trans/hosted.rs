//! The hosted aggregate bracket (face/aggcall.rs, the `agg.arena` protocol): the transition and final calls of an
//! aggregate PG runs through fmgr (nodeAgg.c `advance_transition_function` / `finalize_aggregate`), reached through the
//! statement's aggregate arena (hosts ops/agg/trans/hosted.rs `AggArena`, prepared by exec ops/agg/trans/arena.rs)
//! behind the handle word `AGG_W_HEAD`. The entries are written in the raw child as `contract::host` functions under the
//! one landing pad (D1520's `m6_agg_final_direct` under `m6_agg_final`'s), stashing PG's error and returning `ERROR`,
//! and re-exported here. Each call names its worker's ordinal (the Ctx's): a parallel arena keeps a slot per ordinal
//! (its own calls and aggcontext), the partial states combined by exec's merge.
mod raw;

pub use raw::{m6_agg_combine, m6_agg_final, m6_agg_final_direct, m6_agg_fold, m6_agg_home, m6_agg_home_open, m6_agg_trans, AggHead};

use gravity_fn::PgError;

/// The `agg.arena` protocol's words: the arena's handle.
pub const AGG_WORDS: u16 = 1;
pub const AGG_W_HEAD: usize = 0;

/// aggtrans T6k: the agg.arena Proto argument's bit (lowerv4 fold/hosted.rs `arena_word`, beside D1596's bit 62) for a group
/// fed in the order of the Sort PostgreSQL put under its Agg: exec's agg.arena calls the host's `ordered_fed`, so each
/// aggpresorted ORDER BY aggregate advances per row as its rows come (nodeAgg with `aggsortrequired` false: no run kept,
/// no sort per group at the final).
pub const AGG_ORDERED_FED: u64 = 1 << 61;
/// D1596: the agg.arena Proto argument's bit (lowerv4 fold/hosted.rs `arena_word`) for a plain group whose aggpresorted
/// DISTINCTs fold per input row in its Sort's order: exec's agg.arena calls the host's `presorted_fed` (hosts
/// hosted_presorted.rs). Its home is the agg family's, beside `AGG_ORDERED_FED` (was group's regroup.rs `PRESORTED`, which
/// only the agg family read; rule RA).
pub const AGG_PRESORTED_FED: u64 = 1 << 62;
/// The agg.arena Proto argument's bit for a streamed sorted group (one open group at a time, handed on when the next
/// group's first row comes): exec's agg.arena calls the host's `streamed`, so the first transition after a group's finals
/// resets the aggregate context, as nodeAgg.c agg_retrieve_direct's ReScanExprContext of each aggcontext at a new group
/// (each state's shutdown callbacks run: an ordered-set aggregate's tuplesort_end, ordered_set_shutdown).
pub const AGG_STREAMED: u64 = 1 << 60;

/// One aggregate's state slot in a record, the carry's spill or a state area (`AGG_STATE_BYTES` at 8-byte alignment): the
/// transition value, whether it is NULL, PG's `noTransValue` (a strict transfn's first input becomes the state), and
/// whether the slot holds a state at all, and the aggregate's number (`u32`, the merge's key). A zeroed slot is a group
/// not yet initialized: the first call initializes it (`initialize_aggregate`: the initcond, copied per group when by
/// reference). V4R-375: a keyed record holds no state: its `AggHome` slot is the address of its group's home
/// (`m6_agg_home`), the group's states in a row, and each call names its state there (`home_call`).
pub const STATE_VALUE: usize = 0;
pub const STATE_NULL: usize = 8;
pub const STATE_NOTRANS: usize = 9;
pub const STATE_INIT: usize = 10;
pub const STATE_AGGNO: usize = 12;
pub const AGG_STATE_BYTES: u32 = 16;

/// D1520: a direct argument the host bound at EXECUTE (a constant), one evaluated over the group's row, a NULL.
pub const DIRECT_BOUND: u8 = 0;
pub const DIRECT_VALUE: u8 = 1;
pub const DIRECT_NULL: u8 = 2;

pub const AGG_MAGIC: u64 = 0xa66a_7e4a_a6e0_5ac1;

/// The `aggno` word of a call on state `at` of the group's home its state argument then names (`m6_agg_home`); a bare
/// aggregate number is a call on the state slot itself.
pub const fn home_call(aggno: u16, at: u16) -> u64 {
    (at as u64 + 1) << 32 | aggno as u64
}

#[cold]
fn stale() -> i64 {
    crate::ops::agg::trans::entries::failed(Box::new(PgError::error("gravity: a hosted aggregate call over no live arena"))) // alloc: Cold
}
