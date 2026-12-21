//! LAZY-RECHECK: an UPDATE / DELETE in a statement the lowerer refuses. Almost every refusal of a write names a plan
//! shape ('a write target without a single producer chain', 'a write target on a hash build side under a copied
//! source', a recheck beside an InitPlan, a data-modifying CTE's write outside its redo forms, ...), and those exist for
//! one reason: under READ COMMITTED a row another transaction updated concurrently is rechecked by EvalPlanQual, which
//! reruns the plan over the row's newest version, and each admitted form is a rerun written and proven for one shape.
//! Nothing else in the write depends on the shape: its position is the target's junk ctid (or the driving scan's
//! locator over the target's own scan), its new tuple the child's projection, and the host call is the one every form
//! makes.
//!
//! So a refused statement is lowered once more (lib.rs `lower_in`) with this mode on, and each write `takes` serves then
//! runs with no marks and no recheck of either kind (the runner's, the IR's): a row that needs one (the host's
//! `WRITE_RECHECK`) stops the statement with `UNSUPPORTED_RECHECK`, raised as SQLSTATE 40001 with a retry hint. A
//! statement that meets no concurrently updated row behaves as PostgreSQL's; one that does fails where it was refused
//! before its first row. Refused again in this mode, the statement keeps its first refusal.
//!
//! Served: an UPDATE or DELETE of one result relation that is no view, the target's junk ctid in the child's
//! projection. A MERGE, a row lock and a write of several result relations keep their forms and refusals.
//! shortcut: a recheck fails the statement instead of rerunning the plan; a shape that meets concurrent updates in
//! practice wants its own admitted form.
use gravity_decompose::ops::shared::modifytable::{Member, WriteDesc};
use gravity_decompose::{Am, Op, PipelineGraph, Source};
use gravity_program::Cmd;

use crate::graph::Gx;

/// A write this mode serves (module doc).
fn served(w: &WriteDesc<'_>) -> bool {
    matches!(w.cmd, Cmd::Update | Cmd::Delete) && w.targets.len() == 1 && w.targets[0].junk_col > 0 && !w.members.has(Member::TargetView)
}

/// Whether a refusal of `graph` is worth the second lowering: it holds a write the mode serves, and the switch
/// (`PGRUST_GRAVITY_LAZY_RECHECK=0` or `off` in the server's environment: every refusal as before) is on.
pub(crate) fn applies(graph: &PipelineGraph<'_>) -> bool {
    graph.pipelines.iter().flat_map(|p| p.ops.iter()).any(|o| matches!(o, Op::Write(w) if served(w))) && gravity_driver::env::text("PGRUST_GRAVITY_LAZY_RECHECK").is_none_or(|v| v != "0" && v != "off")
}

/// Whether pipeline `k`'s write runs with no recheck in this lowering.
pub(crate) fn takes(gx: &Gx<'_, '_>, k: usize) -> bool {
    crate::memo::read(crate::memo::key_of(&gx.graph.pipelines), |m| m.lazy) == Some(true) && gx.pipelines().get(k).is_some_and(|p| p.ops.iter().any(|o| matches!(o, Op::Write(w) if served(w))))
}

/// Whether pipeline `k` drives its rows from write `w`'s target's own heap scan: the position is then the driving
/// source's locator, else the junk ctid.
pub(crate) fn own(gx: &Gx<'_, '_>, k: usize, w: &WriteDesc<'_>) -> bool {
    matches!(&gx.pipelines()[k].source, Source::Range { am, scanrelid, relid, .. } | Source::Index { am, scanrelid, relid, .. } | Source::Bitmap { am, scanrelid, relid, .. } | Source::Tid { am, scanrelid, relid, .. } if *am == Am::Heap && *relid == w.plan.target_rel && u32::from(*scanrelid) == w.rti)
}
