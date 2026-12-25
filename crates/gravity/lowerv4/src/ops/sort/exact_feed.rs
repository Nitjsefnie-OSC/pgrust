//! A full sort whose rows feed a sort keyed by a SQL / PL comparator, sorted in PostgreSQL's own
//! order. A Sort over another breaker's rows calls its comparator on the pairs its arrival order meets; PostgreSQL's
//! tuplesort meets the pairs its qsort meets over the rows in the order its child returned them. When that child is itself
//! a plain Sort over a heap scan, PostgreSQL's arrival order is that Sort's qsort (sort_template.h over the rows in heap
//! order, a key tie left as the qsort leaves it). The feeding sort's run here orders by the same qsort in arrival order
//! (the KFLAG_USER run, kernels rowsort.rs `sort_exact`), serially, so the consumer's comparator meets PostgreSQL's pairs.
use gravity_decompose::catalog::Am;
use gravity_decompose::ops::shared::sort::{SortForm, SortKey};
use gravity_decompose::{Op, Source};
use types_nodes::list::NodeList;

use crate::face::runs::Shape;
use crate::frame::px::Px;
use crate::graph::Gx;

/// Sort pipeline `k`'s run shape, one for its producer (lower.rs `RunEnd::over`) and its reader (`make_emit`):
/// `Shape::plan_exact`'s when its run feeds a user comparator's sort (`feeds_user_sort`), with whether it does.
pub(crate) fn shape(px: &Px<'_, '_>, k: usize, keys: &[SortKey], tlist: Option<&NodeList<'_>>, cols: &NodeList<'_>) -> (Shape, bool) {
    let node = px.gx.pipelines()[k].node_id;
    // D1596 (D3375): or the Sort PG put under a plain group whose presorted DISTINCT reads PG's comparator calls and tie order
    let exact = tlist.is_some() && (crate::effects::visible::sort::feeds_user_sort(px.gx, k) || crate::frame::iface::presorted_exact(px.gx, px.arena, k));
    let shape = match exact {
        true => Shape::plan_exact(px, node, keys, tlist, cols),
        false if keys.first().is_some_and(|x| x.apart) && lone_reader(px.gx, k) => Shape::plan_apart(px, node, keys, tlist, cols),
        false => Shape::plan(px, node, keys, tlist, cols),
    };
    (shape, exact)
}

/// Sort pipeline `k`'s run has one reader, a window step that takes its rows one by one as they come (`Op::Running`): the
/// rows alone in their partition may come before the others (kernels ops/sort/raw/apart.rs, `KFLAG_APART`).
fn lone_reader(gx: &Gx<'_, '_>, k: usize) -> bool {
    let ps = gx.pipelines();
    let Some(Op::Sort(d)) = ps[k].ops.last() else { return false };
    let Some(r) = one_reader(gx, k) else { return false };
    matches!(d.form, SortForm::Runs)
        && d.presorted == 0
        && ps[r].ops.iter().find(|o| !matches!(o, Op::Project(_) | Op::Filter(_))).is_some_and(|o| matches!(o, Op::Running(_)))
        && [k, r].iter().all(|&p| !crate::rerun::sets::in_owner_set(gx, p) && !crate::rerun::sets::in_term_set(gx, p))
}

/// The pipeline whose source is breaker pipeline `k`'s rows, where no other one reads them.
pub(crate) fn one_reader(gx: &Gx<'_, '_>, k: usize) -> Option<usize> {
    let ps = gx.pipelines();
    let reads = |r: usize| matches!(ps[r].source, Source::Breaker { slot } if gx.life_of(r, slot).is_some_and(|l| l.0 as usize == k));
    let mut readers = (0..ps.len()).filter(|&r| ps[r].desc.consumes.iter().any(|&s| gx.life_of(r, s).is_some_and(|l| l.0 as usize == k)) || reads(r));
    let (Some(r), None) = (readers.next(), readers.next()) else { return None };
    reads(r).then_some(r)
}

/// Pipeline `r`'s rows come from a feeding sort (`feeds_user_sort`), so they arrive in PostgreSQL's order.
pub(crate) fn fed_exact(gx: &Gx<'_, '_>, r: usize) -> bool {
    let Source::Breaker { slot } = gx.pipelines()[r].source else { return false };
    gx.life_of(r, slot).is_some_and(|l| crate::effects::visible::sort::feeds_user_sort(gx, l.0 as usize))
}

/// Pipeline `k` is a heap scan's rows, through filters and projections only, into one full sort (`SortForm::Runs`).
pub(crate) fn plain_sort(gx: &Gx<'_, '_>, k: usize) -> bool {
    let p = &gx.pipelines()[k];
    let Some((Op::Sort(d), before)) = p.ops.split_last() else { return false };
    matches!(p.source, Source::Range { am: Am::Heap, .. })
        && before.iter().all(|op| matches!(op, Op::Filter(_) | Op::Project(_)))
        && matches!(d.form, SortForm::Runs)
        && d.presorted == 0
        && d.keys.iter().all(|key| !key.own_family && key.no_proc.is_none())
        && crate::frame::iface::run_holds_rows(gx, k)
        && !crate::rerun::sets::in_owner_set(gx, k)
        && !crate::rerun::sets::in_term_set(gx, k)
}
