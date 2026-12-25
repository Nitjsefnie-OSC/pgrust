//! The purger gives warm free superpages past 64 MiB back after 100 ms, whatever `pool_decay_ms` says, and leaves the
//! 64 MiB to it.
#![cfg(target_os = "linux")]

mod common;
use common::*;
use pagepool::*;
use std::time::{Duration, Instant};

#[test]
fn free_memory_past_the_keep_goes_back_before_the_decay() {
    init_with(|c| {
        c.release_mode = 0;
        c.decay_ms = 600_000;
    });
    assert!(start(), "the pool's threads started");
    let h = Hint::new(Class::Task, Tag::OTHER);
    let held: Vec<Span> = (0..96 * MIB / SUPER).map(|_| span(SUPER, h).expect("span")).collect();
    for s in held {
        // SAFETY: a span we hold, written then given back whole.
        unsafe { core::ptr::write_bytes(s.as_ptr(), 0xcd, s.len()) };
        unsafe { give_span(s) };
    }
    let (t0, warm) = (Instant::now(), || stats().warm_dirty + stats().warm_zero);
    while warm() > 64 * MIB {
        assert!(t0.elapsed() < Duration::from_secs(5), "still warm: {:?}", stats());
        std::thread::sleep(Duration::from_millis(10));
    }
    std::thread::sleep(Duration::from_millis(400));
    assert_eq!(warm(), 64 * MIB, "the keep waits for its decay: {:?}", stats());
    stop();
}
