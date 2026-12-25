//! Miri-sized exercise of the regex_dfa_kernel unsafe paths: scan loops,
//! miss/getvacant/install, REG_SMALL cache eviction, backref (cfind),
//! lookahead (lacon), and dirty thread-local scratch reuse across execs.

use mcx::MemoryContext;
use regex::RegMatch;
use regex_core::regex_compile::pg_regcomp;
use regex_core::regex_consts::{REG_ADVANCED, REG_SMALL};
use regex_core::regex_exec::pg_regexec;
use regex_core::regex_locale::pg_set_regex_collation;
use types_core::C_COLLATION_OID;

fn w(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn run(pat: &str, s: &str, eflags: i32, nmatch: usize) -> bool {
    let cx = MemoryContext::new("miri-compile");
    pg_set_regex_collation(cx.mcx(), C_COLLATION_OID).unwrap();
    let re = pg_regcomp(cx.mcx(), &w(pat), REG_ADVANCED, C_COLLATION_OID).unwrap();
    let guts = re.re_guts.as_ref().unwrap();
    let mut pm = vec![RegMatch::UNSET; nmatch];
    pg_regexec(guts, &w(s), 0, &mut pm, eflags).unwrap()
}

#[test]
fn kernel_paths() {
    let long = "abc".repeat(30);
    let cases: &[(&str, &str, bool)] = &[
        ("abcdefgh", "iqjrkabcdefghzzz", true),
        ("[a-z0-9_]+@[a-z0-9]+", "qwertyuiopasdfgh@abc012", true),
        ("(foo|bar|baz)[0-9]", "gggggggbar7gg", true),
        ("(a+)(b+)c\\2", "aabbcbb", true),
        ("x(?=y)", "axy", true),
        ("(x)(y)(z)", "wxyz", true),
        ("[abc]{20,}", &long, true),
        ("nope$", "nope!", false),
    ];
    for rep in 0..3 {
        for (p, s, exp) in cases {
            assert_eq!(run(p, s, 0, 4), *exp, "rep {rep} pattern {p:?}");
            assert_eq!(run(p, s, REG_SMALL, 0), *exp, "REG_SMALL rep {rep} pattern {p:?}");
        }
    }
}

/// The automaton a compiled pattern keeps between match-or-not calls answers as a new one per call does (nmatch 1), over
/// texts long enough to fill its state sets, from every search start, and for the shapes that keep none.
#[test]
fn kept_automaton_answers_as_a_new_one() {
    let cx = MemoryContext::new("kept");
    pg_set_regex_collation(cx.mcx(), C_COLLATION_OID).unwrap();
    let mut x = 7u32;
    let texts: Vec<Vec<u32>> = (0..400)
        .map(|i| {
            (0..i % 23)
                .map(|_| {
                    x = x.wrapping_mul(1_103_515_245).wrapping_add(12345);
                    ['a', 'b', 'c', '.', 'p', 'n', 'g', 'é', '\n', '1'][(x >> 16) as usize % 10] as u32
                })
                .collect()
        })
        .chain([w(""), w(".png"), w("a.png"), w("png"), w("abcabc")])
        .collect();
    for pat in ["\\.(jpe?g|png|gif|webp|pdf|bmp|ico)$", "^a", "[ab]{2,4}c", "", "a|b$", "(a)\\1", "p(?=n)", "x*", "^$", "[ab][^c]{6}[bc]", "(?n)^p"] {
        let re = pg_regcomp(cx.mcx(), &w(pat), REG_ADVANCED, C_COLLATION_OID).unwrap();
        let guts = re.re_guts.as_ref().unwrap();
        let mut hits = 0;
        for t in &texts {
            for start in [0, t.len() as i32 / 2, t.len() as i32] {
                let kept = pg_regexec(guts, t, start, &mut [], 0).unwrap();
                let new = pg_regexec(guts, t, start, &mut [RegMatch::UNSET], 0).unwrap();
                assert_eq!(kept, new, "{pat:?} over {t:?} from {start}");
                hits += kept as usize;
            }
        }
        assert!(hits > 0, "{pat:?} matches nothing");
    }
}
