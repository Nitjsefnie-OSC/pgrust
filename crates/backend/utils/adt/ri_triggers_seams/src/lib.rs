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

// The referencing column of a foreign key whose check says the same for every row of one value: a key of one column,
// compared by an operator of the system's, to a parent that is no partitioned table (`check_memo` remembers its keys by
// the same rule).
seam_core::seam!(
    pub fn ri_fkey_check_column<'mcx>(
        trigger: &Trigger<'mcx>,
        fk_rel: &Relation<'mcx>,
    ) -> PgResult<Option<i16>>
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
    // 256 sets of 4: a statement's few parent keys (several constraints' at once) rarely meet five to a set
    const SETS: usize = 256;
    const WAYS: usize = 4;
    // A constraint that brought this many new keys in a row has a key per row: only every STREAK-th of its keys is
    // remembered from then on, so it does not push the other constraints' few keys out
    const STREAK: u32 = 32;

    struct Memo {
        depth: u32,
        used: bool,
        /// Each slot's constraint, 0 when empty: apart from the keys, so forgetting them all writes 4 KiB.
        cons: Vec<Oid>,
        /// Each slot's key length and bytes.
        keys: Vec<(u8, [u8; KEY_MAX])>,
        /// A constraint (by its oid's low bits) and the keys it brought since one of its keys was last found.
        streaks: [(Oid, u32); 8],
    }

    thread_local! {
        static MEMO: RefCell<Memo> = const { RefCell::new(Memo { depth: 0, used: false, cons: Vec::new(), keys: Vec::new(), streaks: [(0, 0); 8] }) };
    }

    // FNV-1a over the constraint and the key image: the set's first slot
    fn set_of(con: Oid, key: &[u8]) -> usize {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        for b in con.to_le_bytes().iter().chain(key) {
            h = (h ^ *b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
        (h ^ (h >> 32)) as usize % SETS * WAYS
    }

    fn wipe(m: &mut Memo) {
        if m.used {
            m.cons.fill(0);
            m.streaks = [(0, 0); 8];
            m.used = false;
        }
    }

    fn streak(m: &mut Memo, con: Oid) -> &mut u32 {
        let s = &mut m.streaks[con as usize % 8];
        if s.0 != con {
            *s = (con, 0);
        }
        &mut s.1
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

    /// Whether this firing has verified `key` of constraint `con`; a key found moves to its set's first slot, so the
    /// keys in use outlive the ones a constraint with a key per row brings.
    pub fn seen(con: Oid, key: &[u8]) -> bool {
        MEMO.with(|m| {
            let mut m = m.borrow_mut();
            if !m.used {
                return false;
            }
            let at = set_of(con, key);
            let Some(i) = (at..at + WAYS).find(|&i| m.cons[i] == con && m.keys[i].0 as usize == key.len() && m.keys[i].1[..key.len()] == *key) else {
                return false;
            };
            m.cons[at..=i].rotate_right(1);
            m.keys[at..=i].rotate_right(1);
            *streak(&mut m, con) = 0;
            true
        })
    }

    /// Remember that this firing verified `key` of constraint `con` (inside a scope, a key of at most `KEY_MAX` bytes):
    /// in its set's first slot, the others moved one down and the oldest dropped.
    pub fn note(con: Oid, key: &[u8]) {
        if con == 0 || key.len() > KEY_MAX {
            return;
        }
        MEMO.with(|m| {
            let mut m = m.borrow_mut();
            if m.depth == 0 {
                return;
            }
            if m.cons.is_empty() {
                m.cons = vec![0; SETS * WAYS];
                m.keys = vec![(0, [0; KEY_MAX]); SETS * WAYS];
            }
            m.used = true;
            let brought = streak(&mut m, con);
            *brought = brought.saturating_add(1);
            if *brought > STREAK && *brought % STREAK != 0 {
                return;
            }
            let at = set_of(con, key);
            m.cons.copy_within(at..at + WAYS - 1, at + 1);
            m.keys.copy_within(at..at + WAYS - 1, at + 1);
            m.cons[at] = con;
            m.keys[at].0 = key.len() as u8;
            m.keys[at].1[..key.len()].copy_from_slice(key);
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
            let kept = (0..4096u32).filter(|i| seen(1 + i % 3, &i.to_le_bytes())).count();
            assert!(kept > 0 && kept <= SETS * WAYS, "{kept} keys kept");
        }

        /// The keys of a rollup's constraints (a few hundred over three constraints) stay remembered while a fourth
        /// constraint brings a new key with every row: of the few keys' checks, under one in fifty is looked up again.
        #[test]
        fn few_keys_stay_remembered_beside_a_constraint_with_a_key_per_row() {
            let _firing = scope();
            let few = |row: u32| [(1, row % 109), (2, row / 7 % 52), (3, row / 3 % 155)];
            let (mut checks, mut lookups) = (0, 0);
            for row in 0..100_000u32 {
                note(4, &(1_000_000 + row).to_le_bytes());
                for (con, k) in few(row) {
                    checks += 1;
                    if !seen(con, &k.to_le_bytes()) {
                        lookups += 1;
                        note(con, &k.to_le_bytes());
                    }
                }
            }
            assert!(lookups * 50 < checks, "{lookups} lookups for {checks} checks");
        }
    }
}
