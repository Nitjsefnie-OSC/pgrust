//! V4R-277 (M6-FOLD seam): a hosted aggregate's `AggState` slot (lowerv4 face/aggcall.rs, kernels host_abi/v4/m6_agg.rs)
//! is never merged by bytes. `Rec::fold` moves the one held state of a partial into an empty record; two held states are a
//! Bug (the hosted plain merge combines them first, D806): a debug build asserts, a release one raises.
use gravity_abi::breaker::{AggSlot, Candidates, FloatOverflow, HashAgg, KeyKind, Rec, RecordLayout, SlotKind, SubSplit, AGGSTATE_HELD};

/// Slot `j` of the record at `p` holds a state of value word `v` (its held byte set, as the host's first call leaves it).
unsafe fn hold(p: *mut u8, l: &RecordLayout, j: usize, v: u64) {
    let o = l.slot_off(j) as usize;
    (p.add(o) as *mut u64).write_unaligned(v);
    p.add(o + AGGSTATE_HELD).write(1);
}

/// A held state moves into an empty slot (its value word and flags; the slot then valid); an unheld one folds nothing;
/// two held states are a Bug (a debug assert; a release build raises) and the destination keeps its own. Both validity forms.
#[test]
fn a_held_hosted_state_moves_into_an_empty_slot_and_two_raise() {
    assert_eq!(SlotKind::AggState.bytes(), 16);
    for l in [RecordLayout::new(&[], &[SlotKind::Count, SlotKind::AggState]), RecordLayout::new_nn(&[], &[SlotKind::Count, SlotKind::AggState])] {
        let (mut ba, mut bb, mut be) = (vec![0u64; 16], vec![0u64; 16], vec![0u64; 16]);
        let (pa, pb, pe) = (ba.as_mut_ptr() as *mut u8, bb.as_mut_ptr() as *mut u8, be.as_mut_ptr() as *mut u8);
        let (ra, rb, re) = unsafe { (Rec::at(pa, &l), Rec::at(pb, &l), Rec::at(pe, &l)) };
        let word = |p: *mut u8| unsafe { (p.add(l.slot_off(1) as usize) as *const u64).read_unaligned() };
        assert!(!ra.valid(1), "an unheld state is not valid");
        ra.fold(&re).expect("an unheld state folds nothing");
        assert!(!ra.valid(1) && word(pa) == 0);
        unsafe { hold(pb, &l, 1, 0xfeed) };
        re.fold(&rb).expect("a held state moves into an empty slot");
        assert!(re.valid(1), "the moved state is valid");
        assert_eq!(re.slot(1), Some(AggSlot::AggState(0xfeed)));
        unsafe { hold(pa, &l, 1, 0xbeef) };
        let two = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ra.fold(&rb)));
        if cfg!(debug_assertions) {
            assert!(two.is_err(), "two held states assert in a debug build (D806)");
        } else {
            assert_eq!(two.unwrap(), Err(FloatOverflow), "two held states have no byte merge");
        }
        assert_eq!(word(pa), 0xbeef, "the destination keeps its state");
    }
}

/// V4R-375: a keyed hosted record is its key, its count and one word: every record of a group holds its home's address,
/// so an owner's record keeps it over any number of them, in either validity form, read once or again.
#[test]
fn a_groups_records_keep_the_one_address_of_its_home() {
    assert_eq!(SlotKind::AggHome.bytes(), 8);
    let home = 0x7f12_3456_7890u64;
    for l in [RecordLayout::new(&[KeyKind::I64], &[SlotKind::Count, SlotKind::AggHome]), RecordLayout::new_nn(&[KeyKind::I64], &[SlotKind::Count, SlotKind::AggHome])] {
        let mut src = vec![0u64; 3 * l.size() as usize / 8];
        let base = src.as_mut_ptr() as *mut u8;
        for i in 0..3 {
            let r = unsafe { Rec::at(base.add(i * l.size() as usize), &l) };
            r.open(&[7]);
            r.add_count(0, 1);
            r.max_i64(1, home as i64);
        }
        let mut region = vec![0u64; 1024];
        let t = unsafe { HashAgg::at(region.as_mut_ptr() as *mut u8, &l, 16, 8192) };
        for again in 1..=2 {
            assert_eq!(unsafe { t.fold_run(base, 3, SubSplit::NONE, &mut Candidates::none()) }, 3);
            let r = t.find(&[7]).expect("the group");
            assert_eq!((r.count(0), r.slot(1)), (3 * again, Some(AggSlot::AggState(home))));
        }
    }
}
