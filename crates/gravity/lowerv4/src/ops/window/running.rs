//! Road `win.running` (decompose ops/window/running.rs): the step of a WindowAgg that keeps no partition, `Op::Running`
//! over an input in its order. Its frame words hold the last row's partition keys (group/strategies/per_group.rs
//! `RunKeys`), each count so far and the columns each lag reads (its argument is evaluated over them at the next row, where
//! PostgreSQL evaluates it). A row's values are the last row's moved on by one: from
//! their start where a partition key differs. They are stored once the row is through the steps above (`through`): a stop
//! that resumes at the row computes them again from the same words. Serial, as the buffer's fill is. Owner M10-WINDOW.
use gravity_decompose::catalog::typefacts::TypeFacts;
use gravity_decompose::ops::window::running::lag_columns;
use gravity_decompose::ops::window::WinFnKind;
use gravity_decompose::Op;
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{ConvOp, IntBinOp, IntCond, Type, Value};
use gravity_program::{NumTypmod, Rep, Until};
use mcx::{GrowIn, PgBox, PgVec};

use crate::admit::refusal::Reason;
use crate::cell::{At, Cell, CellHome, CellLife, Nullable, Row};
use crate::face::kinds::Face;
use crate::face::step::{ExprMech, StepMech};
use crate::frame::env::Env;
use crate::frame::frame::{Next, StepMaker};
use crate::frame::open::{Base, OpenWord, OpenWords, Scope};
use crate::frame::px::{key_j, ExId, Px, WordKey};
use crate::frame::row::{Carry, RowVals};
use crate::ops::group::strategies::per_group::{run_keys, through, RunKeys};
use crate::ops::window::lower::shape;
use crate::ops::window::rows::{datum_of, ev, Ev};
use crate::ops::Table;

crate::strategies! {
    /// A WindowAgg whose functions need the last row alone keeps no partition (this file). On by default; off (a plain
    /// `win.running`), and where a plan with the step is refused, every window keeps its buffer.
    WIN_RUNNING = 166, "win.running", Window;
}

pub(crate) const ROWS: Table = Table { strategies: &[(WIN_RUNNING, &StepMaker(make))], ..crate::ops::NONE };

/// The values' words, apart from the run keys' (whose tags are bits 55 and up): the function's index from bit 40.
const VALUE_TAG: u64 = 1 << 54;

/// An input column kept from the last row: its word and its NULL flag.
struct Kept {
    col: i16,
    typid: u32,
    tf: TypeFacts,
    words: [i32; 2],
}

enum Kind<'g> {
    /// row_number(): the rows so far.
    Row,
    /// count: the rows so far whose FILTER passes and whose argument is not NULL.
    Count { filter: Option<ExId>, arg: Option<Ev> },
    /// lag: the last row's columns, and the argument over them where it is not the one column itself.
    Lag { cols: PgVec<'g, Kept>, arg: Option<Ev> },
}

struct Func<'g> {
    kind: Kind<'g>,
    res: (Rep, u32),
    /// The count so far.
    word: i32,
}

struct Running<'g> {
    node: i32,
    part: RunKeys<'g>,
    ex: &'static dyn ExprMech,
    natts: usize,
    funcs: PgVec<'g, Func<'g>>,
}

fn make<'g>(px: &mut Px<'g, '_>, k: usize, j: usize) -> PgBox<'g, dyn StepMech + 'g> {
    let p = &px.gx.pipelines()[k];
    let Op::Running(d) = &p.ops[j] else { crate::refuse!(p.node_id, Reason::Bug { payload: "a running window step over another op" }) };
    let node = d.win.plan.plan.plan_node_id;
    if p.desc.is_eligible() || px.union_of(k, j).is_some() {
        shape(node, "win.running: a window step in a parallel or union pipeline (serial only)");
    }
    if d.whole {
        px.whole_read(k);
    }
    let ex = crate::frame::iface::expr_face(&node).0;
    let part = run_keys(px, k, j, node, &d.part);
    let mut funcs = mcx::reserved_in(d.win.functions.len(), px.mcx());
    for (n, f) in d.win.functions.iter().enumerate() {
        let word = |px: &mut Px<'g, '_>, i: u8| px.frame_word(WordKey::Open { face: Face::Step, k, j: key_j(j) ^ VALUE_TAG ^ (n as u64) << 40, i }) as i32 * 8;
        let tf = ex.tf_of(px.gx, f.func.wintype);
        let kind = match f.kind {
            WinFnKind::RowNumber => Kind::Row,
            WinFnKind::Aggregate => Kind::Count {
                filter: f.func.aggfilter.map(|e| ex.compile_at(px, (k, j), e, None, node)),
                arg: f.func.args.iter().next().map(|e| ev(px, ex, Some((k, j)), e, node)),
            },
            WinFnKind::Lag => {
                let (Some(cols), Some(e)) = (lag_columns(f, px.mcx()), f.func.args.iter().next()) else { crate::refuse!(node, Reason::Bug { payload: "a running lag of more than columns" }) };
                let mut kept = mcx::reserved_in(cols.len(), px.mcx());
                for (c, &(col, typid)) in cols.iter().enumerate() {
                    kept.push_in(Kept { col, typid, tf: ex.tf_of(px.gx, typid), words: [word(px, 2 * c as u8), word(px, 2 * c as u8 + 1)] });
                }
                Kind::Lag { cols: kept, arg: e.as_var().is_none().then(|| ev(px, ex, None, e, node)) }
            }
            _ => crate::refuse!(node, Reason::Bug { payload: "a running window function past the last row" }),
        };
        funcs.push_in(Func { kind, res: (Rep::of_storage(tf.typlen, tf.byval), f.func.wintype), word: word(px, 0) });
    }
    mcx::pg_box_dyn!(px.mcx(), Running { node, part, ex, natts: d.win.natts as usize, funcs } => dyn StepMech + 'g)
}

impl Running<'_> {
    /// 1 where the row counts, else 0: its FILTER first, the argument only where that passes.
    fn counts(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, row: &RowVals, i: usize, filter: Option<ExId>, arg: Option<&Ev>) -> Value {
        if filter.is_none() && arg.is_none() {
            return env.one;
        }
        let l_join = b.create_block(&[Type::I64]);
        env.aside(|env| {
            if let Some(f) = filter {
                let ok = self.ex.pred(b, env, self.node, row, f);
                let l_yes = b.create_block(&[]);
                b.cond_br(ok, (l_yes, &[]), (l_join, &[env.zero]));
                b.switch_to(l_yes);
            }
            let one = match arg {
                Some(e) => {
                    let (_, null) = datum_of(b, env, self.ex, self.node, row, e, 0x5000 + i as u16);
                    b.select(null, env.zero, env.one)
                }
                None => env.one,
            };
            b.br(l_join, &[one]);
        });
        b.switch_to(l_join);
        b.block_params(l_join)[0]
    }
}

impl Running<'_> {
    /// Lag `i` at `row`: `arg` (or the one column) over the last row's `cols`, NULL where none is in the partition.
    fn last(&self, b: &mut FunctionBuilder<'_>, env: &mut Env, st: Value, row: &RowVals, same: Value, i: usize, cols: &[Kept], arg: Option<&Ev>) -> (Value, Option<Value>) {
        let load = |b: &mut FunctionBuilder<'_>, zero: Value, k: &Kept| {
            let (w, n) = (b.load(Type::I64, st, k.words[0]), b.load(Type::I64, st, k.words[1]));
            (w, b.icmp(IntCond::Ne, n, zero))
        };
        let Some(e) = arg else {
            let (w, n) = load(b, env.zero, &cols[0]);
            let t = b.bconst(true);
            return (b.select(same, w, env.zero), Some(b.select(same, n, t)));
        };
        let l_last = b.create_block(&[]);
        let l_join = b.create_block(&[Type::I64, Type::Bool]);
        let t = b.bconst(true);
        b.cond_br(same, (l_last, &[]), (l_join, &[env.zero, t]));
        b.switch_to(l_last);
        env.aside(|env| {
            let mut last = copy(row);
            for (c, k) in cols.iter().enumerate() {
                let (w, n) = load(b, env.zero, k);
                last.cols[k.col as usize - 1] = Some(last.row.cells.len() as u16);
                last.row.cells.push_in(step_cell((Rep::of_storage(k.tf.typlen, k.tf.byval), k.typid), LAST_CELLS + c as u16, true));
                last.vals.push_in((w, Some(n)));
            }
            let (w, n) = datum_of(b, env, self.ex, self.node, &last, e, 0x5800 + i as u16);
            b.br(l_join, &[w, n]);
        });
        b.switch_to(l_join);
        let ps = b.block_params(l_join);
        (ps[0], Some(ps[1]))
    }
}

/// The last row's cells, numbered past the functions' results.
const LAST_CELLS: u16 = 0x4000;

/// A value this step computes, live for the row.
fn step_cell((rep, typid): (Rep, u32), col: u16, null: bool) -> Cell {
    let life = CellLife { until: Until::Row, home: CellHome::FrameSlot };
    Cell { rep, typid, num: NumTypmod::NONE, life, at: At::Step { k: 0, col }, null: if null { Nullable::Maybe } else { Nullable::Never } }
}

fn copy<'e>(row: &RowVals<'e>) -> RowVals<'e> {
    RowVals { row: Row { cells: row.row.cells.clone() }, vals: row.vals.clone(), cols: row.cols.clone(), carry: row.carry.copy_in(*row.vals.allocator()), next: row.next, at: row.at }
}

impl StepMech for Running<'_> {
    fn open_words(&self, w: &mut OpenWords) {
        self.part.declare(w);
        for f in self.funcs.iter() {
            let mut declare = |off| w.declare(OpenWord { what: "running window value", base: Base::Words, off, ty: Type::I64, init: 0, scope: Scope::Open });
            match &f.kind {
                Kind::Lag { cols, .. } => cols.iter().flat_map(|c| c.words).for_each(&mut declare),
                _ => declare(f.word),
            }
        }
    }

    fn lower<'e>(&self, b: &mut FunctionBuilder<'_>, env: &mut Env<'e, '_>, row: &RowVals, next: Next<'_, 'e>) -> Carry<'e> {
        let st = self.part.words(env);
        let keys = self.part.images(b, env, row);
        let same = self.part.same(b, env, &keys);
        // each function's value and NULL flag, and the words that take their place in its frame words
        let mut vals: PgVec<'_, Option<(Value, Option<Value>)>> = mcx::reserved_in(self.funcs.len(), env.mcx);
        let mut kept: PgVec<'_, (i32, Value)> = mcx::reserved_in(2 * self.funcs.len(), env.mcx);
        self.funcs.iter().for_each(|_| vals.push_in(None));
        // PostgreSQL's WindowAgg runs its plain functions, then its aggregates
        for aggs in [false, true] {
            for (i, f) in self.funcs.iter().enumerate().filter(|(_, f)| matches!(f.kind, Kind::Count { .. }) == aggs) {
                vals[i] = Some(match &f.kind {
                    Kind::Lag { cols, arg } => {
                        for k in cols.iter() {
                            let Some(c) = row.col(k.col) else { crate::refuse!(self.node, Reason::Bug { payload: "a running lag of a column the row does not carry" }) };
                            let mut cx = env.lx(b, self.node);
                            let (d, null) = crate::rep::datum(&mut cx, c, &k.tf);
                            env.memo = cx.memo;
                            let w = b.select(null, env.zero, d);
                            let nw = b.conv(ConvOp::Zext, Type::I64, null);
                            kept.push_in((k.words[0], w));
                            kept.push_in((k.words[1], nw));
                        }
                        self.last(b, env, st, row, same, i, cols, arg.as_ref())
                    }
                    Kind::Row | Kind::Count { .. } => {
                        let inc = match &f.kind {
                            Kind::Count { filter, arg } => self.counts(b, env, row, i, *filter, arg.as_ref()),
                            _ => env.one,
                        };
                        let last = b.load(Type::I64, st, f.word);
                        let last = b.select(same, last, env.zero);
                        let n = b.int_bin(IntBinOp::Add, last, inc);
                        kept.push_in((f.word, n));
                        (n, None)
                    }
                });
            }
        }
        // the window's row: the input's columns, then the functions'
        let mut out = copy(row);
        out.cols.resize_in(self.natts, None);
        for (i, (f, v)) in self.funcs.iter().zip(vals.iter()).enumerate() {
            let Some((v, null)) = *v else { crate::refuse!(self.node, Reason::Bug { payload: "a running window function without its value" }) };
            out.cols.push_in(Some(out.row.cells.len() as u16));
            out.row.cells.push_in(step_cell(f.res, i as u16, null.is_some()));
            out.vals.push_in((v, null));
        }
        let one = env.one;
        let store = |b: &mut FunctionBuilder<'_>| {
            self.part.store(b, st, one, &keys);
            for &(off, v) in kept.iter() {
                b.store(st, off, v);
            }
        };
        let mcx = env.mcx;
        let c = through(b, env, &out, next, &store, mcx);
        store(b);
        c
    }
}
