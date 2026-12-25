//! Road `win.running` (decompose ops/window/running.rs): the step of a WindowAgg that keeps no partition, `Op::Running`
//! over an input in its order. Its frame words hold the last row's partition keys (group/strategies/per_group.rs
//! `RunKeys`), each count so far and each value a lag hands on. A row's values are the last row's moved on by one: from
//! their start where a partition key differs. They are stored once the row is through the steps above (`through`): a stop
//! that resumes at the row computes them again from the same words. Serial, as the buffer's fill is. Owner M10-WINDOW.
use gravity_decompose::catalog::typefacts::TypeFacts;
use gravity_decompose::ops::window::running::lag_column;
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

enum Kind {
    /// row_number(): the rows so far.
    Row,
    /// count: the rows so far whose FILTER passes and whose argument is not NULL.
    Count { filter: Option<ExId>, arg: Option<Ev> },
    /// lag: the last row's column, its NULL flag in the second word.
    Lag { col: i16, tf: TypeFacts },
}

struct Func {
    kind: Kind,
    res: (Rep, u32),
    words: [i32; 2],
}

struct Running<'g> {
    node: i32,
    part: RunKeys<'g>,
    ex: &'static dyn ExprMech,
    natts: usize,
    funcs: PgVec<'g, Func>,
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
        let mut word = |i: u8| px.frame_word(WordKey::Open { face: Face::Step, k, j: key_j(j) ^ VALUE_TAG ^ (n as u64) << 40, i }) as i32 * 8;
        let words = [word(0), word(1)];
        let tf = ex.tf_of(px.gx, f.func.wintype);
        let kind = match f.kind {
            WinFnKind::RowNumber => Kind::Row,
            WinFnKind::Aggregate => Kind::Count {
                filter: f.func.aggfilter.map(|e| ex.compile_at(px, (k, j), e, None, node)),
                arg: f.func.args.iter().next().map(|e| ev(px, ex, Some((k, j)), e, node)),
            },
            WinFnKind::Lag => match lag_column(f) {
                Some(col) => Kind::Lag { col, tf },
                None => crate::refuse!(node, Reason::Bug { payload: "a running lag of no column" }),
            },
            _ => crate::refuse!(node, Reason::Bug { payload: "a running window function past the last row" }),
        };
        funcs.push_in(Func { kind, res: (Rep::of_storage(tf.typlen, tf.byval), f.func.wintype), words });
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

impl StepMech for Running<'_> {
    fn open_words(&self, w: &mut OpenWords) {
        self.part.declare(w);
        for f in self.funcs.iter() {
            let lag = matches!(f.kind, Kind::Lag { .. });
            for off in f.words.into_iter().take(1 + lag as usize) {
                w.declare(OpenWord { what: "running window value", base: Base::Words, off, ty: Type::I64, init: 0, scope: Scope::Open });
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
                let last = b.load(Type::I64, st, f.words[0]);
                let last = b.select(same, last, env.zero);
                vals[i] = Some(match &f.kind {
                    Kind::Lag { col, tf } => {
                        let Some(c) = row.col(*col) else { crate::refuse!(self.node, Reason::Bug { payload: "a running lag of a column the row does not carry" }) };
                        let mut cx = env.lx(b, self.node);
                        let (d, null) = crate::rep::datum(&mut cx, c, tf);
                        env.memo = cx.memo;
                        let w = b.select(null, env.zero, d);
                        let nw = b.conv(ConvOp::Zext, Type::I64, null);
                        kept.push_in((f.words[0], w));
                        kept.push_in((f.words[1], nw));
                        let ln = b.load(Type::I64, st, f.words[1]);
                        let ln = b.select(same, ln, env.one);
                        (last, Some(b.icmp(IntCond::Ne, ln, env.zero)))
                    }
                    Kind::Row | Kind::Count { .. } => {
                        let inc = match &f.kind {
                            Kind::Count { filter, arg } => self.counts(b, env, row, i, *filter, arg.as_ref()),
                            _ => env.one,
                        };
                        let n = b.int_bin(IntBinOp::Add, last, inc);
                        kept.push_in((f.words[0], n));
                        (n, None)
                    }
                });
            }
        }
        // the window's row: the input's columns, then the functions'
        let mut out = RowVals { row: Row { cells: row.row.cells.clone() }, vals: row.vals.clone(), cols: row.cols.clone(), carry: row.carry.copy_in(*row.vals.allocator()), next: row.next, at: row.at };
        out.cols.resize_in(self.natts, None);
        for (i, (f, v)) in self.funcs.iter().zip(vals.iter()).enumerate() {
            let Some((v, null)) = *v else { crate::refuse!(self.node, Reason::Bug { payload: "a running window function without its value" }) };
            let life = CellLife { until: Until::Row, home: CellHome::FrameSlot };
            out.cols.push_in(Some(out.row.cells.len() as u16));
            out.row.cells.push_in(Cell { rep: f.res.0, typid: f.res.1, num: NumTypmod::NONE, life, at: At::Step { k: 0, col: i as u16 }, null: if null.is_some() { Nullable::Maybe } else { Nullable::Never } });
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
