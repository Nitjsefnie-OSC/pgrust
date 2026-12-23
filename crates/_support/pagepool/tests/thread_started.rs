//! `thread_started`: after a thread's start every small run it took holds the pages up to its last used block only, the
//! blocks read as written, and the runs take again. A binary of its own: `PoolAlloc` is its global allocator.
#![cfg(all(feature = "global", target_os = "linux"))]

use core::alloc::{GlobalAlloc, Layout};
use pagepool::PoolAlloc;

#[global_allocator]
static A: PoolAlloc = PoolAlloc;

const RUN: usize = 64 << 10;
const PAGE: usize = 4096;

#[test]
fn a_started_thread_keeps_the_pages_it_uses() {
    std::thread::spawn(|| {
        let sizes = [64usize, 256, 512, 1024];
        let take = |n: usize| -> Vec<(usize, usize)> {
            // SAFETY: non-zero layouts; each block is written within its size.
            sizes.iter().flat_map(|&s| (0..n).map(move |_| (s, s))).map(|(s, _)| unsafe {
                let p = A.alloc(Layout::from_size_align(s, 8).unwrap());
                assert!(pagepool::owns(p));
                p.write_bytes(s as u8 | 1, s);
                (p as usize, s)
            }).collect()
        };
        let resident = |p: usize| pagepool::residency_seam(p & !(RUN - 1), RUN, false).expect("a reading").0;
        let (kept, more) = (take(3), take(200));
        for (p, s) in more {
            // SAFETY: ours, freed once.
            unsafe { A.dealloc(p as *mut u8, Layout::from_size_align(s, 8).unwrap()) };
        }
        let before: usize = kept.iter().step_by(3).map(|&(p, _)| resident(p)).sum();
        assert!(before >= 2 * RUN, "the freed blocks' pages were resident: {before}");
        pagepool::thread_started();
        for w in kept.chunks(3) {
            // SAFETY: live blocks of the test's.
            assert!(w.iter().all(|&(p, s)| unsafe { core::slice::from_raw_parts(p as *const u8, s) }.iter().all(|&b| b == s as u8 | 1)));
        }
        // the test's blocks lie in a run's first pages; a few classes also hold the harness's own
        let after: usize = kept.iter().step_by(3).map(|&(p, _)| resident(p)).sum();
        assert!(after <= sizes.len() * 3 * PAGE && after < before / 4, "{after} of {before}");
        let again = take(200);
        let mut all: Vec<(usize, usize)> = kept.iter().chain(&again).copied().collect();
        all.sort();
        assert!(all.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0), "blocks are distinct");
    })
    .join()
    .unwrap();
}
