//! A sort row's text by its address. A varlena column that a hash join's build holds in its own records need not be copied
//! into the run: the row keeps the address in the column's datum word and its var slot stays empty, as a NULL's, which
//! every copier of runs, the spill codec and the reader (`point_images`) leave as it is; a key's compare follows the
//! address (kernels ops/sort/raw/rowsort.rs `RowCmp::text`). The build's slot then lives through the sort's reader
//! (`hold`). Decided a row at a time beside the plan: a build that spilled, or a compressed or external image, is copied.
use gravity_abi::breaker::HASHBUILD_ENTRY;
use gravity_decompose::join::JoinDesc;
use gravity_decompose::Op;
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{ConvOp, IntBinOp, IntCond, Type, Value};
use gravity_kernels::host_abi::ROWCMP_KEYS;
use gravity_program::{Home, LifeId, Rep, Until};
use types_nodes::primnodes::{INNER_VAR, OUTER_VAR};
use types_nodes::Node;

use crate::cell::{CellHome, CellLife};
use crate::face::runs::{Form, Shape};
use crate::frame::env::Env;
use crate::frame::frame::Mechs;
use crate::frame::iface::breaker_of;
use crate::frame::px::Px;
use crate::frame::row::RowVals;
use crate::graph::Gx;

/// The largest build, as planned, kept for the reader: it can no longer spill once rows point into it.
const MOST: u64 = 64 << 20;

/// Column `col` of the run lies in the records of build `build`, the pipeline's `consumed`th slot.
#[derive(Clone, Copy)]
pub(crate) struct Held {
    pub(crate) col: usize,
    build: usize,
    consumed: usize,
}

/// The columns of sort pipeline `k`'s run that may be held by address, their builds filed to live through its reader.
pub(crate) fn columns(px: &mut Px<'_, '_>, k: usize, s: &Shape) -> Vec<Held> {
    let mut out = Vec::new(); // alloc: Program
    let gx = px.gx;
    let ps = gx.pipelines();
    // a pass over spilled rows reads other cells; a set run again, or run where its value is first read, frees by its own rule
    if px.ident(k) != k || !gx.graph.reruns.is_empty() || !gx.graph.init_plans.is_empty() || !gx.graph.unions.is_empty() {
        return out;
    }
    let Some(r) = super::exact_feed::one_reader(gx, k).filter(|&r| r < ps.len() && k < r && !ps[r].ops.iter().any(|o| matches!(o, Op::Join(JoinDesc::Merge { .. })))) else { return out };
    for (col, c) in s.cols.iter().enumerate() {
        // a key past the ones `RowCmp` holds, or one under a hosted comparator, reads its copy
        let copied = s.keys.iter().enumerate().any(|(i, x)| x.col as usize == col && x.tail != 0 && (i >= ROWCMP_KEYS || x.proc != 0));
        if !matches!(c.form, Form::Var { .. }) || copied {
            continue;
        }
        let Some((slot, build)) = built(gx, k, ps[k].ops.len() - 1, OUTER_VAR, col as i16 + 1) else { continue };
        let d = &ps[build].desc;
        let small = |rows: u64, a: &[u64; 4]| (rows.saturating_mul(a[0]) <= MOST) as u64;
        let alone = (build + 1..=r).all(|j| breaker_of(&ps[j].desc).is_none_or(|b| b.slot != slot));
        if !alone || gravity_lower::inputs::key::decide(build, true, d.build_rows, small, [HASHBUILD_ENTRY as u64 + d.row_width as u64, 0, 0, 0]) == 0 {
            continue;
        }
        if let Some(consumed) = px.consumed(k, slot) {
            out.push(Held { col, build, consumed }); // alloc: Program
            px.held_texts.push((build, r)); // alloc: Program
        }
    }
    out
}

/// The build whose record holds column `a` (read as `varno`) of the row entering op `pos` of pipeline `k`, and its slot:
/// back through projections of plain columns and past joins that hand on their outer row.
fn built(gx: &Gx<'_, '_>, k: usize, pos: usize, varno: i32, a: i16) -> Option<(u8, usize)> {
    crate::stack_check();
    let ps = gx.pipelines();
    let shapes = |op: &Op<'_>| matches!(op, Op::Project(_) | Op::Join(_));
    let i = ps[k].ops[..pos].iter().rposition(shapes)?;
    match &ps[k].ops[i] {
        Op::Project(l) if varno == OUTER_VAR => {
            let v = l.iter().filter_map(|n: Node<'_>| n.as_target_entry()).find(|te| te.resno == a)?.expr.as_var().filter(|v| v.varlevelsup == 0)?;
            built(gx, k, i, v.varno, v.varattno)
        }
        Op::Join(JoinDesc::Probe { .. } | JoinDesc::Merge { .. } | JoinDesc::Nest { .. }) if varno == OUTER_VAR => built(gx, k, i, OUTER_VAR, a),
        Op::Join(JoinDesc::Probe { slot, .. }) if varno == INNER_VAR => {
            let build = gx.life_of(k, *slot)?.0 as usize;
            (build < k && matches!(ps[build].ops.last(), Some(Op::Join(JoinDesc::Build { .. })))).then_some((*slot, build))
        }
        _ => None,
    }
}

/// `held` without the columns whose cell in `row` is not a varlena of its build's record.
pub(crate) fn in_records(held: &[Held], row: &RowVals<'_>) -> Vec<Held> {
    // a column a projection handed on says that a breaker's record holds it, not whose: `built` has found that build
    let lies = |h: &&Held| {
        let home = |l: CellLife| l.home == CellHome::Record(LifeId(h.build as u16)) || l.until == Until::Life && l.home == CellHome::Lane(Home::Breaker);
        row.col(h.col as i16 + 1).is_some_and(|c| c.cell.rep == Rep::VarlenaPtr && home(c.cell.life))
    };
    let out: Vec<Held> = held.iter().filter(lies).copied().collect(); // alloc: Program
    if !out.is_empty() {
        fires::fire("lower.sort.held_text"); // shapecheck fire signal: a sort's row keeps a text by its address
    }
    out
}

/// Whether the non-NULL varlena at `v` may be held: its build did not spill, its header is a plain or a short one.
pub(crate) fn holds(b: &mut FunctionBuilder<'_>, env: &Env, h: Held, v: Value) -> Value {
    let region = crate::ops::hashjoin::build::region(b, env, Some(h.consumed));
    let spill = b.load_zext(Type::I8, region, crate::ops::hashjoin::spill::build::SPILL as i32);
    let whole = b.icmp(IntCond::Eq, spill, env.zero);
    let p = b.conv(ConvOp::IntToPtr, Type::Ptr, v);
    let head = b.load_zext(Type::I8, p, 0);
    let (three, two) = (b.iconst(Type::I64, 3), b.iconst(Type::I64, 2));
    let form = b.int_bin(IntBinOp::And, head, three);
    let (here, inside) = (b.icmp(IntCond::Ne, form, two), b.icmp(IntCond::Ne, head, env.one));
    let plain = b.int_bin(IntBinOp::And, here, inside);
    b.int_bin(IntBinOp::And, whole, plain)
}

/// The builds whose texts a sort's rows point at live through that sort's reader and the passes that run its rows again.
pub(crate) fn hold(px: &Px<'_, '_>, mechs: &[Mechs<'_>], pipelines: &mut [gravity_program::Pipeline]) {
    for &(build, reader) in &px.held_texts {
        let made = mechs.iter().position(|m| m.k == build);
        let last = mechs.iter().rposition(|m| px.after_of(m.k) == reader);
        if let (Some(p), Some(last)) = (made, last) {
            pipelines[p].live_through = pipelines[p].live_through.max(last as i16);
        }
    }
}
