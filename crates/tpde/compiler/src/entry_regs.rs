//! Registers carried into a block (`CompilerTarget::INHERIT_REGS`): what every edge into it leaves in the same register.
//!
//! The compiler keeps one linear state, so a block that is not the only-entry successor of the one laid out before it
//! starts with empty registers and loads every value again from its slot. Each forward edge writes down here which
//! registers hold a value that lives into its target and that the slot holds too (`spill_before_branch` stored it); a
//! later edge into the same block keeps what it agrees with. A block all of whose predecessors were compiled before it
//! starts with what is left. An edge gets no code for this, and a register the block's code wants is taken without a
//! store, so nothing but the loads changes.

use mcx::Mcx;
use tpde_base::ValLocalIdx;
use tpde_core::{register_file::Assignment, Reg};
use tpde_util::{misc::BitSetIterator, SmallVectorGuard};
use types_error::PgResult;

const NONE: u32 = u32::MAX;
const REGS: usize = 64;

#[derive(Clone, Copy)]
struct Entry {
    /// Blocks with an edge into this one, and how many of them have been seen.
    preds: u32,
    seen: u32,
    /// The block whose edge was counted last: two edges out of one block count once.
    source: u32,
    slot: u32,
    mask: u64,
}

pub(crate) struct EntryRegs<'m> {
    blocks: SmallVectorGuard<'m, Entry, 32>,
    /// `REGS` places a block that waits for its turn; a slot goes back once its block has started.
    places: SmallVectorGuard<'m, Assignment, 1>,
    free: SmallVectorGuard<'m, u32, 16>,
}

impl<'m> EntryRegs<'m> {
    pub(crate) fn new(mcx: Mcx<'m>) -> Self {
        Self { blocks: SmallVectorGuard::new(mcx), places: SmallVectorGuard::new(mcx), free: SmallVectorGuard::new(mcx) }
    }

    pub(crate) fn begin(&mut self, blocks: usize) -> PgResult<()> {
        self.places.clear();
        self.free.clear();
        self.blocks.clear();
        self.blocks.resize(blocks, Entry { preds: 0, seen: 0, source: NONE, slot: NONE, mask: 0 })
    }

    /// Before anything is compiled: `source` has an edge to `target`.
    pub(crate) fn count(&mut self, source: u32, target: u32) {
        let e = &mut self.blocks[target as usize];
        if e.source != source {
            e.source = source;
            e.preds += 1;
        }
    }

    pub(crate) fn counted(&mut self) {
        for e in self.blocks.iter_mut() {
            e.source = NONE;
        }
    }

    /// `source` branches to `target` with the registers `used`; `holds` names what one of them carries into it, if
    /// anything.
    pub(crate) fn edge(&mut self, source: u32, target: u32, used: u64, holds: impl Fn(Reg) -> Option<Assignment>) -> PgResult<()> {
        let mut e = self.blocks[target as usize];
        let first = e.slot == NONE;
        if e.source != source {
            e.source = source;
            e.seen += 1;
        }
        if first {
            e.slot = match self.free.last().copied() {
                Some(slot) => {
                    let _ = self.free.pop();
                    slot
                }
                None => {
                    let slot = (self.places.len() / REGS) as u32;
                    self.places.resize(self.places.len() + REGS, Assignment { local_idx: ValLocalIdx::new(NONE), part: 0 })?;
                    slot
                }
            };
        }
        let base = e.slot as usize * REGS;
        let mut mask = 0;
        for id in BitSetIterator::<false>::new(if first { used } else { used & e.mask }) {
            let Some(held) = holds(Reg::new(id)) else { continue };
            let place = &mut self.places[base + id as usize];
            if first {
                *place = held;
            } else if *place != held {
                continue;
            }
            mask |= 1 << id;
        }
        e.mask = mask;
        self.blocks[target as usize] = e;
        Ok(())
    }

    /// `block` starts: `take` gets each register every edge into it agrees on.
    pub(crate) fn start(&mut self, block: u32, mut take: impl FnMut(Reg, Assignment)) -> PgResult<()> {
        let e = self.blocks[block as usize];
        if e.slot == NONE {
            return Ok(());
        }
        if e.seen == e.preds {
            for id in BitSetIterator::<false>::new(e.mask) {
                take(Reg::new(id), self.places[e.slot as usize * REGS + id as usize]);
            }
        }
        self.free.push(e.slot)
    }
}
