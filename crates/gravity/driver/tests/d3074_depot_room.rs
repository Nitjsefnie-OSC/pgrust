//! D3074: what a take does to the parked regions when none of them serves it. From 8 MiB on the least recently put make
//! way, up to the ask's bytes, so a statement's peak does not hold them beside the fresh region (`RegionDepot::make_way`);
//! the price is a fresh mapping when the same plan runs again (+12 ms a run where a repeated group-by's 922 MB of worker
//! shares went). A smaller ask drops nothing, nor does any ask drop a region larger than itself. A parked region covering
//! the ask is fitted to it (R1 to R3). One test: the depot is process-wide.

use gravity_driver::{try_region, REGIONS};

const MIB: usize = 1 << 20;

fn put_new(bytes: usize) {
    REGIONS.put(try_region(bytes).expect("unarmed pool"));
}

#[test]
fn a_fresh_draw_takes_the_place_of_parked_regions() {
    REGIONS.trim();

    // a 24 MiB take fits none of these: the first two of 10 MiB in the order they were put go, then the 1 MiB one; the
    // third of 10 MiB has no room left in the ask, and the one of 300 MiB is larger than it
    for mib in [10, 300, 10, 10, 1] {
        put_new(mib * MIB);
    }
    let parked = || (REGIONS.stats().entries, REGIONS.stats().bytes / MIB);
    let small = REGIONS.take(2 * MIB + 1, None).expect("a fresh region");
    assert_eq!(parked(), (5, 331), "a small ask drops nothing");
    drop(small);
    let before = REGIONS.stats().evictions;
    let fresh = REGIONS.take(24 * MIB, None).expect("a fresh region");
    assert_eq!((parked(), REGIONS.stats().evictions), ((2, 310), before + 3));
    drop(fresh);
    REGIONS.trim();

    // a 256 MiB region parked; a 1 MiB take maps fresh and leaves it parked (past four times the ask)
    put_new(256 * MIB);
    let small = REGIONS.take(MIB, None).expect("a fresh region");
    let s = REGIONS.stats();
    assert_eq!((s.entries, s.bytes), (1, 256 * MIB), "a small draw keeps a large parked region");
    drop(small);

    // a take the parked region covers is served by it, fitted to the ask
    let hit = REGIONS.take(250 * MIB, None).expect("the parked region");
    assert_eq!((hit.len(), hit.whole()), (250 * MIB, 256 * MIB), "fitted to the ask, its tail kept");
    assert_eq!(REGIONS.stats().entries, 0);
    drop(hit);

    REGIONS.trim();
}
