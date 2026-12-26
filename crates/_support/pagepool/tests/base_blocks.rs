//! `blocks_on_base_pages`: the pool zone's blocks and spans on base pages, after a give-back by remap too; a region of
//! `pool_lazy_min` and more stays advised huge.
#![cfg(target_os = "linux")]

mod common;
use common::*;
use pagepool::*;

fn flag(p: usize, want: &str) -> bool {
    let maps = std::fs::read_to_string("/proc/self/smaps").unwrap();
    let mut inside = false;
    for l in maps.lines() {
        let range = l.split_once(' ').and_then(|(r, _)| r.split_once('-'));
        if let Some((Ok(lo), Ok(hi))) = range.map(|(lo, hi)| (usize::from_str_radix(lo, 16), usize::from_str_radix(hi, 16))) {
            inside = lo <= p && p < hi;
        } else if let Some(f) = l.strip_prefix("VmFlags:").filter(|_| inside) {
            return f.split_whitespace().any(|f| f == want);
        }
    }
    panic!("no mapping holds {p:#x}")
}

#[test]
fn base_blocks() {
    let h = Hint::new(Class::Task, Tag::OTHER);
    let (small, large) = (4 * SUPER, 64 << 20);
    let thp = std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").is_ok_and(|s| !s.contains("[never]"));
    assert!(!blocks_on_base_pages(), "the pool is off");
    setup();
    let was = take(small, 64, h).expect("a span").cast::<u8>().as_ptr() as usize;
    assert!(!thp || flag(was, "hg"), "as the pool opens its zone");
    assert!(blocks_on_base_pages());
    let p = was;
    assert!(flag(p, "nh"), "a span under pool_lazy_min");
    // SAFETY: the span we hold, then its free.
    unsafe {
        (p as *mut u8).write_bytes(7, small);
        give(core::ptr::NonNull::new(p as *mut u8).unwrap(), small);
    }
    flush_shelf();
    purge_now(usize::MAX, None);
    assert_eq!(resident(p, small), 0, "given back");
    assert!(!flag(p, "hg"), "given back by remap: not advised huge again");
    let r = take(large, 64, h).expect("a region").cast::<u8>().as_ptr() as usize;
    assert!(!thp || flag(r, "hg"), "a region past pool_lazy_min");
    // SAFETY: ours, freed once.
    unsafe { give(core::ptr::NonNull::new(r as *mut u8).unwrap(), large) };
    let base = |s: &Span| s.as_ptr() as usize;
    let regions = |tag| span(1 << 30, Hint::new(Class::Session, tag)).expect("a region");
    let arena = regions(Tag::PROGRAM);
    assert!(flag(base(&arena), "nh"), "a program arena, of which a session touches the start alone");
    let at = base(&arena);
    // SAFETY: ours, given once each.
    unsafe { give_span(arena) };
    let region = regions(Tag::REGION);
    assert_eq!(base(&region), at, "the warm region is taken again");
    assert!(!thp || flag(at, "hg"), "by an owner that fills it");
    // SAFETY: as above.
    unsafe { give_span(region) };
    let arena = regions(Tag::PROGRAM);
    assert!(base(&arena) == at && flag(at, "nh"), "and by an arena once more");
    // SAFETY: as above.
    unsafe { give_span(arena) };
}
