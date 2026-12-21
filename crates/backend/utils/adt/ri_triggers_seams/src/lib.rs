use types_error::PgResult;
use types_rel::Relation;
use types_trigger::Trigger;
use types_tuple::HeapTupleData;

/// C TriggerData reduced to what the RI trigger functions read; tg_trigtuple
/// is the fired row (INSERT new / DELETE old / UPDATE old), tg_newtuple the
/// UPDATE new row.
pub struct RiTriggerData<'a, 'mcx> {
    pub tg_event: u32,
    pub tg_relation: &'a Relation<'mcx>,
    pub tg_trigtuple: &'a HeapTupleData<'a>,
    pub tg_newtuple: Option<&'a HeapTupleData<'a>>,
    pub tg_trigger: &'a Trigger<'mcx>,
}

seam_core::seam!(
    pub fn ri_fkey_trigger<'mcx>(
        mcx: mcx::Mcx<'mcx>,
        tgfoid: types_core::Oid,
        tgdata: &RiTriggerData<'_, 'mcx>,
    ) -> PgResult<()>
);

seam_core::seam!(
    pub fn ri_initial_check<'mcx>(
        mcx: mcx::Mcx<'mcx>,
        trigger: &Trigger<'mcx>,
        fk_rel: &Relation<'mcx>,
        pk_rel: &Relation<'mcx>,
    ) -> PgResult<bool>
);

// new_slot is None for a DELETE event (C passes newslot = NULL); the queue
// calls both for UPDATE and DELETE events (trigger.c AfterTriggerSaveEvent).
seam_core::seam!(
    pub fn ri_fkey_fk_upd_check_required<'mcx>(
        mcx: mcx::Mcx<'mcx>,
        trigger: &Trigger<'mcx>,
        rel: &Relation<'mcx>,
        old_slot: &HeapTupleData<'_>,
        new_slot: Option<&HeapTupleData<'_>>,
    ) -> PgResult<bool>
);

seam_core::seam!(
    pub fn ri_fkey_pk_upd_check_required<'mcx>(
        mcx: mcx::Mcx<'mcx>,
        trigger: &Trigger<'mcx>,
        rel: &Relation<'mcx>,
        old_slot: &HeapTupleData<'_>,
        new_slot: Option<&HeapTupleData<'_>>,
    ) -> PgResult<bool>
);

// Statement-level UPDATE/DELETE events run the same *_upd_check_required
// entry with NULL slots (trigger.c:6470): ri_FetchConstraintInfo rejects
// every SQL-creatable trigger before either slot is read.
seam_core::seam!(
    pub fn ri_fkey_stmt_check_required<'mcx>(
        trigger: &Trigger<'mcx>,
        rel: &Relation<'mcx>,
        rel_is_pk: bool,
    ) -> PgResult<()>
);

seam_core::seam!(
    pub fn ri_partition_remove_check<'mcx>(
        mcx: mcx::Mcx<'mcx>,
        trigger: &Trigger<'mcx>,
        fk_rel: &Relation<'mcx>,
        pk_rel: &Relation<'mcx>,
    ) -> PgResult<()>
);

/// The parent keys one firing of the AFTER trigger queue has already verified, so a statement inserting many rows
/// under one parent runs the referenced-row lookup once per key, not once per row.
///
/// An entry says: in this firing, RI_FKey_check found the parent row for this constraint and these key bytes and
/// locked it FOR KEY SHARE. Until the firing ends, or a trigger other than an RI_FKey_check runs, nothing can remove
/// that row: another transaction waits on the row lock, and this one runs no statement of its own in between. The
/// queue opens a `Scope` around each firing and calls `clear` after every other trigger; outside a scope nothing is
/// remembered.
pub mod check_memo {
    use core::cell::RefCell;
    use types_core::Oid;

    /// The longest key image remembered; a longer key is looked up every time.
    pub const KEY_MAX: usize = 40;
    const SLOTS: usize = 256;

    #[derive(Clone, Copy)]
    struct Slot {
        con: Oid,
        len: u8,
        key: [u8; KEY_MAX],
    }

    struct Memo {
        depth: u32,
        used: bool,
        slots: Vec<Slot>,
    }

    thread_local! {
        static MEMO: RefCell<Memo> = const { RefCell::new(Memo { depth: 0, used: false, slots: Vec::new() }) };
    }

    // FNV-1a over the constraint and the key image: one slot per hash, a colliding key takes the slot over
    fn slot_of(con: Oid, key: &[u8]) -> usize {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        for b in con.to_le_bytes().iter().chain(key) {
            h = (h ^ *b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
        (h ^ (h >> 32)) as usize % SLOTS
    }

    fn wipe(m: &mut Memo) {
        if m.used {
            m.slots.iter_mut().for_each(|s| s.con = 0);
            m.used = false;
        }
    }

    /// One firing of the queue; a firing nested inside it starts and ends empty.
    pub struct Scope(());

    pub fn scope() -> Scope {
        MEMO.with(|m| {
            let mut m = m.borrow_mut();
            wipe(&mut m);
            m.depth += 1;
        });
        Scope(())
    }

    impl Drop for Scope {
        fn drop(&mut self) {
            let _ = MEMO.try_with(|m| {
                let mut m = m.borrow_mut();
                wipe(&mut m);
                m.depth -= 1;
            });
        }
    }

    /// Forget every key: a trigger that is not an RI_FKey_check has run.
    pub fn clear() {
        MEMO.with(|m| wipe(&mut m.borrow_mut()));
    }

    /// Whether this firing has verified `key` of constraint `con`.
    pub fn seen(con: Oid, key: &[u8]) -> bool {
        MEMO.with(|m| {
            let m = m.borrow();
            m.used && {
                let s = &m.slots[slot_of(con, key)];
                s.con == con && s.len as usize == key.len() && s.key[..key.len()] == *key
            }
        })
    }

    /// Remember that this firing verified `key` of constraint `con` (inside a scope, a key of at most `KEY_MAX` bytes).
    pub fn note(con: Oid, key: &[u8]) {
        if con == 0 || key.len() > KEY_MAX {
            return;
        }
        MEMO.with(|m| {
            let mut m = m.borrow_mut();
            if m.depth == 0 {
                return;
            }
            if m.slots.is_empty() {
                m.slots = vec![Slot { con: 0, len: 0, key: [0; KEY_MAX] }; SLOTS];
            }
            let s = &mut m.slots[slot_of(con, key)];
            s.con = con;
            s.len = key.len() as u8;
            s.key[..key.len()].copy_from_slice(key);
            m.used = true;
        });
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn a_key_is_remembered_only_inside_a_firing_and_until_another_trigger_runs() {
            note(7, b"k");
            assert!(!seen(7, b"k"), "nothing is remembered outside a firing");
            {
                let _firing = scope();
                assert!(!seen(7, b"k"));
                note(7, b"k");
                assert!(seen(7, b"k"));
                assert!(!seen(8, b"k"), "another constraint's key");
                assert!(!seen(7, b"k2") && !seen(7, b""), "another key");
                note(7, &[1; KEY_MAX + 1]);
                assert!(!seen(7, &[1; KEY_MAX + 1]), "a key past KEY_MAX is never remembered");
                clear();
                assert!(!seen(7, b"k"), "another trigger ran");
                note(7, b"k");
                {
                    let _nested = scope();
                    assert!(!seen(7, b"k"), "a nested firing starts empty");
                    note(7, b"n");
                }
                assert!(!seen(7, b"n") && !seen(7, b"k"), "and leaves the outer one empty");
                note(7, b"k");
                assert!(seen(7, b"k"));
            }
            assert!(!seen(7, b"k"), "the firing ended");
        }

        #[test]
        fn every_key_of_a_firing_is_either_remembered_or_forgotten_never_confused() {
            let _firing = scope();
            for i in 0..4096u32 {
                note(1 + i % 3, &i.to_le_bytes());
            }
            for i in 0..4096u32 {
                assert!(!seen(1 + (i + 1) % 3, &i.to_le_bytes()), "key {i} under a constraint that never checked it");
            }
            assert!((0..4096u32).filter(|i| seen(1 + i % 3, &i.to_le_bytes())).count() <= SLOTS);
            assert!(seen(1 + 4095 % 3, &4095u32.to_le_bytes()), "the newest key holds its slot");
        }
    }
}
