//! merge.join's lazy inner over a spool (W8-D1236-CLASSC, D1236 class C): the inner ends in a Materialize (decompose's
//! keyless spool, PG's Material: both pulled row by row) over a node that acts only through its ONE lazy input, made before
//! it: an INNER / SEMI / RIGHT / RIGHT ANTI merge's (MERGE R3 (ii)) or a D824 probe's, which fires before that node hands a
//! row on, inside its FIRST pull (PG's MJFillOuter hands a LEFT / ANTI row on first: D1236). Its rows are then only
//! filtered, projected or a nest loop's outer (a LIMIT, gate or probe may leave it unpulled: D1236), so the parent's (ii)
//! group reads the spool whole at INITIALIZE_INNER, where a Sort inner acts. Parent INNER / LEFT / SEMI / ANTI over a quiet
//! outer; never over a CTE's store, which fills only at its readers' pulls (D2178). (EXPLAIN ANALYZE of any Merge Join
//! is the row executor's: exec v4/m12.rs HEAP.) `unread`: a spooled inner that shows nothing waits for the outer's first
//! row too, so an empty outer never reads it. A helper file (ROWS = NONE). Owner M11-MERGE. Budget 80 lines.
use gravity_abi::breaker::BreakerKind;
use gravity_decompose::join::JoinDesc;
use gravity_decompose::{Op, Source};
use mcx::{CollectIn, PgVec};
use types_nodes::jointype::JoinType;

use crate::effects::visible::merge::may_act_but;
use crate::face::kinds::KindId;
use crate::frame::px::Px;
use crate::ops::shared::lazy::{LazyImpl, LazyMech};

/// Merge `(k, j)` of type `jt` over pipeline `inner` in slot `slot`, not Sort-ended: its (ii) group may read it whole.
pub(crate) fn first_pull(px: &Px<'_, '_>, (k, j): (usize, usize), inner: usize, slot: u8, jt: JoinType) -> bool {
    let (gx, p) = (px.gx, &px.gx.pipelines()[inner]);
    let own: PgVec<'_, u8> = p.desc.consumes.iter().copied().filter(|&s| gx.life_of(inner, s).is_some_and(|l| px.lazy.contains(&(l.0 as usize, inner)))).collect_in(px.mcx());
    let at = p.ops.iter().position(|op| matches!(op, Op::Join(JoinDesc::Merge { slot, .. } | JoinDesc::Probe { slot, .. }) if own == [*slot]));
    let hands = |op: &Op<'_>| !matches!(op, Op::Join(JoinDesc::Merge { jointype, .. }) if !matches!(*jointype, JoinType::JOIN_INNER | JoinType::JOIN_SEMI | JoinType::JOIN_RIGHT | JoinType::JOIN_RIGHT_ANTI));
    let plain = |ops: &[Op<'_>]| ops.iter().all(|op| matches!(op, Op::Filter(_) | Op::Project(_) | Op::Join(JoinDesc::Nest { .. } | JoinDesc::Spool)));
    matches!(crate::frame::iface::end_breaker(gx, inner), Some(BreakerKind::Materialize))
        && matches!(jt, JoinType::JOIN_INNER | JoinType::JOIN_LEFT | JoinType::JOIN_SEMI | JoinType::JOIN_ANTI)
        && at.is_some_and(|a| hands(&p.ops[a]) && plain(&p.ops[a + 1..]))
        && !may_act_but(gx, k, j, Some(slot))
        && !crate::effects::visible::merge::inner_may_act(gx, inner, usize::MAX, own.first().copied())
        && gx.run_arms(inner).is_empty() // D2026: one pipeline fills the spool
        && !gx.cte_write(inner) // D2178: a CTE's store fills only at its readers' pulls (m8_cte_pull), never in a build wait
}

/// Merge `(k, j)` over a quiet spooled inner: its fill deferred to the outer's first matchable row (`Px::lazy`), its
/// consumed index and wait, as PG's ExecMergeJoin fetches no inner row under an empty outer. An optimisation alone, so
/// `None` (the inner runs whole first) wherever deferring meets a form another part of the program refuses or runs
/// slower: a Sort-ended inner or a parallel pipeline in the group (a deferred one runs serial), a rerun set, a statement
/// that writes or locks, a hash drain in the group, a top drain (D2561), a pipeline between that may raise, a feeder of the
/// inner that stays outside the group (its slot may be gone by then), a group member's slot filled again up to the merge's
/// own end (the driver refuses a slot produced over a live one, L3). The outer and what is read beside it may act: a quiet
/// inner moved past it shows nothing. Only the ops before the merge must be quiet, since the row they made re-enters.
pub(crate) fn unread(px: &mut Px<'_, '_>, (k, j): (usize, usize), inner: usize, slot: u8, jt: JoinType) -> Option<(usize, &'static dyn LazyMech)> {
    use types_nodes::nodes_enums::CmdType;
    let gx = px.gx;
    let ps = gx.pipelines();
    let select = gx.graph.stmt.is_some_and(|s| s.commandType == CmdType::CMD_SELECT && s.rowMarks.iter().next().is_none() && !s.hasModifyingCTE);
    let form = matches!(crate::frame::iface::end_breaker(gx, inner), Some(BreakerKind::Materialize))
        && matches!(jt, JoinType::JOIN_INNER | JoinType::JOIN_LEFT | JoinType::JOIN_SEMI | JoinType::JOIN_ANTI)
        && gx.run_arms(inner).is_empty()
        && !gx.cte_write(inner)
        && crate::effects::visible::merge::quiet(gx, k, j)
        && (0..ps.len()).all(|x| crate::frame::program::top_drain(gx, x).is_none());
    if !select || !form {
        return None;
    }
    let consumed = px.consumed(k, slot)?;
    let src = |x: usize| if let Source::Breaker { slot } = ps[x].source { Some(slot) } else { None };
    let first: PgVec<'_, u8> = ps[k].desc.consumes.iter().copied().filter(|&s| s != slot).chain(src(k)).collect_in(px.mcx());
    let lz: &'static dyn LazyMech = crate::frame::iface::kind_impl::<LazyImpl>(&ps[k].node_id, KindId::JoinInner).0;
    let group = lz.group(px, inner, k, consumed, slot, &first)?;
    let rerun = |x: usize| gx.graph.reruns.iter().any(|r| r.pipelines.contains(&(x as u16)));
    let drains = |x: usize| ps[x].ops.iter().any(|op| matches!(op, Op::Join(JoinDesc::Drain { .. } | JoinDesc::Probe { marks: true, .. })));
    let fed = crate::ops::mergejoin::lazy_outer::lives(gx, inner, ps[inner].desc.consumes.iter().copied().chain(src(inner)));
    let refilled = |x: usize| ps[x].desc.produces().is_some_and(|s| (x + 1..=k).any(|c| !group.contains(&c) && ps[c].desc.produces() == Some(s)));
    let raises = px.lazy_raises.borrow().iter().any(|&(b, q, _)| (b, q) == (inner, k));
    if raises || rerun(k) || !fed.iter().all(|x| group.contains(x)) || group.iter().any(|&x| rerun(x) || drains(x) || refilled(x) || ps[x].desc.is_eligible()) {
        return None;
    }
    group.into_iter().for_each(|x| px.lazy.push((x, k))); // alloc: Program
    fires::fire("merge.inner.unread"); // shapecheck fire signal
    Some((consumed, lz))
}
