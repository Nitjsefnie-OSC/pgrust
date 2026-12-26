//! `strcoll_l` answered at the first character that differs.
//!
//! glibc's comparison goes level by level; on the first level it compares the first weights of the two strings' characters, one
//! after the other, and weighs a common start of the two like the rest: some 3,800 instructions for two paths of 110 characters.
//! Where no two ASCII characters are weighed as one (`ch` in Czech) and no ASCII character's first weight is the beginning of
//! another's, two ASCII strings compare on that level as their first differing characters with a weight do. glibc's own tables
//! say whether that is so ([`of`]; locale/weight.h `findidx`, string/strcoll_l.c). A tie on the level, or a character that is not
//! ASCII up to one behind the two that differ (`l·` is weighed as one), is `strcoll_l`'s to answer.
use libc::{c_char, c_int, locale_t};

/// Each ASCII character's first weight, its first byte on top; 0: the first level passes over it.
pub(crate) type Weights = [u32; 128];

#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub(crate) fn of(lt: locale_t) -> Option<&'static Weights> {
    extern "C" {
        fn nl_langinfo_l(item: c_int, loc: locale_t) -> *mut c_char;
    }
    // <langinfo.h>: _NL_COLLATE_NRULES is LC_COLLATE's item 0, then the rule sets, the bytes' table and the weights
    const NRULES: c_int = 3 << 16;
    /// locale/coll-lookup.h's and locale/localeinfo.h's `sort_backward` and `sort_position`.
    const OTHER_ORDER: u8 = 2 | 4;
    // SAFETY: a live locale; the four items are glibc's own, a word and three tables that live as long as it.
    let item = |n: c_int| unsafe { nl_langinfo_l(NRULES + n, lt) };
    let nrules = item(0) as usize as u32 as usize;
    let (rules, table, weights, extra) = (item(1) as *const u8, item(2) as *const i32, item(3) as *const u8, item(4) as *const u8);
    if nrules == 0 || rules.is_null() || table.is_null() || weights.is_null() || extra.is_null() {
        return None;
    }
    let mut first = [0u32; 128];
    let mut lens = [0u32; 128];
    for c in 1..128 {
        // SAFETY: the table has an entry a byte. One below 0 is the place of the sequences that start with the byte
        // (`alone`); any other holds the rule set above 24 bits of the place of the weights, which begin with their number.
        let (rule, n, at) = unsafe {
            let i = match *table.add(c) {
                i if i < 0 => alone(extra.add(i.unsigned_abs() as usize))?,
                i => i,
            };
            let at = weights.add(i as usize & 0xff_ffff);
            (*rules.add((i >> 24) as usize * nrules), *at as u32, at.add(1))
        };
        if rule & OTHER_ORDER != 0 || n > 4 {
            return None;
        }
        lens[c] = n;
        // SAFETY: `n` weights stand there.
        first[c] = (0..n).fold(0, |w, k| w | (unsafe { *at.add(k as usize) } as u32) << (24 - 8 * k));
    }
    let weighed = || (1..128).filter(|&c| lens[c] != 0);
    let begins = |a: usize, b: usize| lens[a] < lens[b] && (first[a] ^ first[b]) >> (32 - 8 * lens[a]) == 0;
    if weighed().any(|a| first[a] == 0 || weighed().any(|b| begins(a, b))) {
        return None;
    }
    Some(&*Box::leak(Box::new(first))) // alloc: a locale_t is never freed either
}

/// The table's entry of a byte that also starts sequences, from their list at `at` (`findidx`): each has its entry, the number
/// of its further bytes, those bytes (twice in a range, whose entry is below 0) and room up to a multiple of four; the byte alone
/// is the last, without further bytes. `None`: a sequence goes on with an ASCII character.
///
/// # Safety
/// `at` is the start of such a list.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
unsafe fn alone(mut at: *const u8) -> Option<i32> {
    loop {
        // SAFETY: the caller's; the list ends with the entry that returns.
        unsafe {
            let (i, n) = ((at as *const i32).read_unaligned(), *at.add(4) as usize);
            if n == 0 {
                return (i >= 0).then_some(i);
            }
            if (*at.add(5)).is_ascii() {
                return None;
            }
            at = at.add(4 + (1 + if i < 0 { 2 * n } else { n }).next_multiple_of(4));
        }
    }
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
pub(crate) fn of(_lt: locale_t) -> Option<&'static Weights> {
    None
}

/// The order of `a` and `b` where the first level tells it.
#[inline]
pub(crate) fn compare(a: &[u8], b: &[u8], first: &Weights) -> Option<i32> {
    if a.is_empty() || b.is_empty() {
        return None;
    }
    const HIGH: u64 = 0x8080_8080_8080_8080;
    let mut n = 0;
    for (x, y) in a.as_chunks::<8>().0.iter().zip(b.as_chunks::<8>().0) {
        let x = u64::from_ne_bytes(*x);
        if x != u64::from_ne_bytes(*y) || x & HIGH != 0 {
            break;
        }
        n += 8;
    }
    // the weight of the next character that has one, 0 behind the last; `None`: a character the table does not hold
    let next = |s: &[u8], at: &mut usize| loop {
        let Some(&c) = s.get(*at) else { return Some(0) };
        *at += 1;
        if c == 0 || s.get(*at).is_some_and(|c| !c.is_ascii()) {
            return None;
        }
        match first.get(c as usize) {
            None => return None,
            Some(0) => {}
            Some(&w) => return Some(w),
        }
    };
    let (mut i, mut j) = (n, n);
    loop {
        let (x, y) = (next(a, &mut i)?, next(b, &mut j)?);
        if x != y {
            return Some(if x < y { -1 } else { 1 });
        }
        if x == 0 {
            return None;
        }
    }
}

#[cfg(all(test, target_os = "linux", target_env = "gnu"))]
mod tests {
    /// Random strings of few characters, many with a common start, against `strcoll_l` itself, in every locale at hand
    /// (LOCALES= more); en_US has the weights.
    #[test]
    fn the_first_level_answers_as_strcoll() {
        let more = std::env::var("LOCALES").unwrap_or_default();
        let mut seed = 7u64;
        let mut draw = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        for name in ["en_US.UTF-8"].into_iter().chain(more.split_whitespace()) {
            let lt = crate::libc_locale::newlocale_all(name).unwrap();
            let Some(first) = super::of(lt) else {
                assert_ne!(name, "en_US.UTF-8");
                eprintln!("{name}: no weights");
                continue;
            };
            let mut told = 0;
            for round in 0..200_000 {
                let set: &[u8] = [&b"ab"[..], b"aAbB-/_ .", b"/home/-claude_projects 0123456789.jsonl", b"chCHdzszlyL'\"~\x01\x1f\x7f"][round % 4];
                let mut text = |n: u64| (0..draw(n)).map(|_| set[draw(set.len() as u64) as usize]).collect::<Vec<u8>>();
                let start = text(40);
                let mut side = || [&start[..], &text(6)].concat();
                let (mut a, mut b) = (side(), side());
                if round % 20 < 3 {
                    a.extend_from_slice(["é", "l·", "·x"][round % 20].as_bytes());
                }
                let got = super::compare(&a, &b, first);
                a.push(0);
                b.push(0);
                let want = crate::libc_locale::strcoll_l_for_tests(&a, &b, lt);
                if let Some(got) = got {
                    told += 1;
                    assert_eq!(got, want.signum(), "{name}: {:?} {:?}", String::from_utf8_lossy(&a), String::from_utf8_lossy(&b));
                }
            }
            eprintln!("{name}: {told} of 200000 told by the first level");
            assert!(told > 100_000);
        }
    }
}
