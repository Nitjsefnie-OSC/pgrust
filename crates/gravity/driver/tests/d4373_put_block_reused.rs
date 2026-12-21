//! D4373: a sort's block past W and G (`SPILL_WORK_WITHIN`: the statement's mapped temp file) is held free at its give and
//! taken again by the next ask of its size class it covers, so a sort's runs share one put copy; a larger ask of its size
//! class unmaps the free one before it maps anew. One test: it installs the process's spill factory and arms the process-wide pool.

use gravity_driver_rig as common;

use std::rc::Rc;
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering::Relaxed};
use std::sync::Arc;
use std::time::Duration;

use common::*;
use gravity_abi::program::{work_give, work_within};
use gravity_driver::mem::spill_host::v4;
use gravity_driver::{footprint, install_spill_factory, Entry, Grant, SpillFactory, SpillSet, TempMap, POOL, POOL_FRACTION_WHOLE, REGIONS};

const MIB: u64 = 1 << 20;
const NULLS: [u8; 1] = [0];

/// A session's spill sets as the server's: the rig's sets, and past the pool a temp file mapped shared, unlinked once
/// mapped (`map_temp`).
struct FileRoad;

impl SpillFactory for FileRoad {
    fn create(&self) -> gravity_driver::Result<Box<dyn SpillSet>> {
        MEM_SPILL.create()
    }

    fn map_temp(&self, bytes: usize) -> gravity_driver::Result<Option<TempMap>> {
        use std::os::fd::AsRawFd;
        static N: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!("d4373-{}-{}", std::process::id(), N.fetch_add(1, Relaxed)));
        let f = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&path).expect("a temp file");
        f.set_len(bytes as u64).expect("its length");
        let m = TempMap::shared(f.as_raw_fd(), bytes);
        std::fs::remove_file(&path).expect("unlinked once mapped");
        Ok(m)
    }

    fn maps_temp(&self) -> bool {
        true
    }
}

static FILE_ROAD: FileRoad = FileRoad;

#[test]
fn a_put_block_past_the_grant_is_mapped_once_for_the_asks_it_covers() {
    assert!(install_spill_factory(&FILE_ROAD), "this binary owns the process's spill factory");
    let program = Arc::new(p_group_share(4));
    let want = Grant::of(64 * MIB);
    let need = footprint(want, &program, 1);
    POOL.gate(0);
    REGIONS.trim();
    gravity_driver::DEPOT.trim();
    POOL.arm(2 * need);
    let res = Rc::new(POOL.admit_need(want, &|g| footprint(g, &program, 1), Duration::from_millis(10)).expect("admitted"));
    res.set_pool_fraction(POOL_FRACTION_WHOLE);
    let mut derive = FakeDerive::ranges(RangeTable::new(24, 10));
    let mut entry = Entry::new(2);
    let flag = AtomicU8::new(0);
    let mut sink = LegSink::new();
    let mut b = binding(&[8], &NULLS, &mut sink, &flag);
    let exec = entry.start(None, &program, &mut derive, &mut b, res.clone()).expect("started");
    let ctx = exec.node().ctx();
    // G held whole: every block below is past W and G
    let carved = res.hold(res.left()).expect("G's room held");
    let maps = || v4::SPILL_MAPPED.load(Relaxed);
    let held = || exec.node().owner_mapped_bytes();
    // SAFETY (every call below): the leader's context, bound for the statement, on this thread; a block is given once
    let put = |bytes: u64| unsafe { work_within(ctx, bytes, false) }.expect("a block of the grant's road");
    let (m0, h0) = (maps(), held());

    let a = put(4 * MIB);
    assert!(!a.is_null());
    assert_eq!((maps() - m0, held() - h0), (1, 4 * MIB), "the first ask maps the statement's temp file");
    unsafe { work_give(ctx, a) };
    assert_eq!(held() - h0, 4 * MIB, "given: held free, not unmapped");
    let again = put(3 * MIB);
    assert_eq!((again, maps() - m0), (a, 1), "the next run's smaller ask takes the free block");
    unsafe { work_give(ctx, again) };

    let larger = put(5 * MIB);
    assert_eq!((maps() - m0, held() - h0), (2, 5 * MIB), "a larger ask maps anew, the free block of its class unmapped");
    let small = put(MIB);
    assert_eq!((maps() - m0, held() - h0), (3, 6 * MIB), "a block in use is not taken: another is mapped");
    unsafe {
        work_give(ctx, larger);
        work_give(ctx, small);
    }
    assert_eq!((put(5 * MIB), maps() - m0, held() - h0), (larger, 3, 6 * MIB), "a free block of another size class stays");
    unsafe { work_give(ctx, larger) };
    let index = put(MIB);
    assert_eq!((index, maps() - m0), (small, 3), "a small ask takes the free block of its own class");
    let scratch = put(MIB);
    assert_eq!((maps() - m0, held() - h0), (4, 7 * MIB), "and never the free put block: another small one is mapped");
    assert_eq!((put(5 * MIB), maps() - m0), (larger, 4), "so the put copy finds its block free");
    unsafe {
        work_give(ctx, index);
        work_give(ctx, scratch);
    }

    // runs a few bytes apart: the block is mapped a sixteenth of its power of two up and serves them all
    let run = put(64 * MIB - 344);
    assert_eq!((maps() - m0, held() - h0), (5, 71 * MIB), "the first run's put copy, mapped up to 64 MiB");
    unsafe { work_give(ctx, run) };
    assert_eq!((put(64 * MIB - 40), maps() - m0), (run, 5), "a later run a few bytes longer takes it again");

    drop(carved);
    entry.end(exec, false);
    drop(res);
    drop(entry);
    REGIONS.trim();
    gravity_driver::DEPOT.trim();
    assert_eq!(POOL.held(), 0, "every byte back at the statement's end");
    POOL.arm(0);
}
