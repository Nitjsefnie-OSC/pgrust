//! Debug aid: `GRAVITY_CORPUS=<folder>` compiles every `.ir` file in it and prints, per file and in sum, the code's bytes
//! and the allocator's events (static, and weighted by the frontend's block frequencies). Ignored unless it is set.
//! `GRAVITY_CORPUS_PASSES` (5) is how often each is compiled for the time: the instructions of two runs with different
//! passes, subtracted, are the compiler's own.
#![cfg(target_arch = "x86_64")]
use gravity_ir::text::parse_program;
use mcx::MemoryContext;

#[test]
fn frame_traffic_of_a_corpus() {
    let Ok(dir) = std::env::var("GRAVITY_CORPUS") else { return };
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "ir")).collect();
    files.sort();
    let passes: u32 = std::env::var("GRAVITY_CORPUS_PASSES").map_or(5, |n| n.parse().unwrap());
    let (mut bytes, mut count, mut weighted, mut skipped, mut ns) = (0, [0u32; 12], [0f64; 12], 0, 0u128);
    for f in &files {
        let text = std::fs::read_to_string(f).unwrap();
        let Ok(p) = parse_program(&text, &|_| Some(0x1000)) else {
            skipped += 1;
            continue;
        };
        let ctx = MemoryContext::new("corpus");
        let c = gravity_tpde::compile_recording(ctx.mcx(), &p).unwrap_or_else(|e| panic!("{f:?}: {e:?}"));
        let (mut n, mut w) = ([0u32; 12], [0f64; 12]);
        for i in 0..p.funcs.len() {
            let s = c.regalloc_summary(gravity_ir::Func(i as u32));
            for k in 0..12 {
                n[k] += s.count[k];
                w[k] += f64::from(s.weighted[k]);
            }
        }
        let t = std::time::Instant::now();
        for _ in 0..passes {
            gravity_tpde::compile(ctx.mcx(), &p).unwrap();
        }
        ns += t.elapsed().as_nanos() / u128::from(passes);
        println!("{} bytes {} spill {} reload {} phi_ld {} phi_st {} | {:.0} {:.0}", &f.file_name().unwrap().to_str().unwrap()[..8], c.code_bytes(), n[0], n[1], n[3], n[4], w[0], w[1]);
        bytes += c.code_bytes();
        for k in 0..12 {
            count[k] += n[k];
            weighted[k] += w[k];
        }
    }
    println!("all {} files, {skipped} unread: bytes {bytes}, compile {} us", files.len(), ns / 1000);
    for (k, name) in gravity_tpde::REGALLOC_KINDS.iter().enumerate() {
        println!("  {name:12} {:8} {:14.0}", count[k], weighted[k]);
    }
}
