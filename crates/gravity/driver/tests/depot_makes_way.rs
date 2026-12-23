//! A fresh region takes the place of parked ones none of which fits it: the least recently put go, up to the fresh one's
//! bytes; a larger one stays, and a small ask drops nothing. One test: the depot is process-wide.

use gravity_driver::{try_region, REGIONS};

const MIB: usize = 1 << 20;

#[test]
fn a_fresh_region_takes_the_place_of_parked_ones() {
    REGIONS.trim();
    for mib in [10, 300, 10, 10, 1] {
        REGIONS.put(try_region(mib * MIB).expect("unarmed pool"));
    }
    let parked = || (REGIONS.stats().entries, REGIONS.stats().bytes / MIB);
    assert_eq!(parked(), (5, 331));
    // no region of at most four times the ask covers it, and it is small
    drop(REGIONS.take(2 * MIB + 1, None).expect("a small region"));
    assert_eq!(parked(), (5, 331), "a small ask drops nothing");
    // 24 MiB: the first two of 10 MiB in the order they were put, then the 1 MiB one; not the third, not the 300
    let fresh = REGIONS.take(24 * MIB, None).expect("a fresh region");
    assert_eq!(parked(), (2, 310));
    drop(fresh);
    REGIONS.trim();
}
