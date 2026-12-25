//! The payload of a by-reference datum (lower.md §15.11) on both backends: `siphash::varlena` over images with 1-byte and
//! 4-byte headers finds the payload's bytes through TPDE and the interpreter; a compressed inline image and a TOAST
//! pointer set `bad`.
use gravity_expr::siphash::varlena;
use gravity_ir::builder::ProgramBuilder;
use gravity_ir::{Func, Type};

/// The ctx the test function reads: the datum pointer in, the payload and the verdict out.
#[repr(C)]
struct Frame {
    datum: u64,
    ptr: u64,
    len: u64,
    bad: u64,
}

fn ir() -> (gravity_ir::Program, Func) {
    let mut pb = ProgramBuilder::new();
    let f = pb.declare_func("payload", &[Type::Ptr], &[Type::I64]);
    let mut b = pb.define(f);
    let ctx = b.params()[0];
    let datum = b.load(Type::Ptr, ctx, 0);
    let v = varlena(&mut b, datum);
    b.store(ctx, 8, v.ptr);
    b.store(ctx, 16, v.len);
    b.store(ctx, 24, v.bad);
    let zero = b.iconst(Type::I64, 0);
    b.ret(&[zero]);
    drop(b);
    (pb.finish(), f)
}

/// A varlena image of `bytes`: the 1-byte header when it fits (`short`), else the 4-byte header; `flag`
/// ORed into the first byte (2: compressed; a `0x01` first byte alone: a TOAST pointer).
fn image(bytes: &[u8], short: bool, flag: u8) -> Vec<u8> {
    let mut v = Vec::new();
    if short {
        assert!(bytes.len() + 1 <= 127);
        v.push((((bytes.len() + 1) as u8) << 1 | 1) | flag);
    } else {
        v.extend_from_slice(&((((bytes.len() + 4) as u32) << 2) | flag as u32).to_le_bytes());
    }
    v.extend_from_slice(bytes);
    v.extend_from_slice(&[0xa5; 16]); // slack: the words loop never reads past `len`, but the buffer is real
    v
}

/// The payload's offset in the image, its length and the verdict.
fn run(code: &gravity_program::Code, img: &[u8]) -> (u64, u64, u64) {
    let mut fr = Frame { datum: img.as_ptr() as u64, ptr: 0, len: 0, bad: 0 };
    // SAFETY: the frame is the ctx the function reads; the image is live for the call.
    let r = unsafe { code.call((&mut fr as *mut Frame).cast()) };
    assert_eq!(r, 0);
    (fr.ptr - fr.datum, fr.len, fr.bad)
}

#[test]
fn both_headers_give_the_payload_on_both_backends() {
    let (ir, f) = ir();
    gravity_ir::verify::verify(&ir).unwrap_or_else(|e| panic!("{e:?}"));
    let codes = [("tpde", gravity_backend::mapped(&ir, f).unwrap_or_else(|e| panic!("tpde: {}", e.message()))), ("interp", gravity_backend::interp(ir.clone(), f).unwrap())];
    for len in (0..=40usize).chain([63, 64, 100, 122, 123, 126, 127, 128, 200, 1000, 4097]) {
        for short in [true, false] {
            if short && len + 1 > 127 {
                continue;
            }
            let img = image(&vec![0xff; len], short, 0);
            for (arm, code) in &codes {
                assert_eq!(run(code, &img), (if short { 1 } else { 4 }, len as u64, 0), "{arm} len {len} short {short}");
            }
        }
    }
}

#[test]
fn a_compressed_or_external_image_is_bad() {
    let (ir, f) = ir();
    let codes = [("tpde", gravity_backend::mapped(&ir, f).unwrap_or_else(|e| panic!("tpde: {}", e.message()))), ("interp", gravity_backend::interp(ir.clone(), f).unwrap())];
    let compressed = image(b"twelve bytes", false, 2);
    let mut toast = vec![0x01u8, 18];
    toast.extend_from_slice(&[0u8; 24]);
    for (arm, code) in &codes {
        let (_, _, bad) = run(code, &compressed);
        assert_eq!(bad, 1, "{arm}: a compressed inline image");
        let (_, _, bad) = run(code, &toast);
        assert_eq!(bad, 1, "{arm}: a TOAST pointer");
    }
}

extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut u8, len: usize) -> i32;
    fn getpagesize() -> i32;
}

/// A 1-byte-header datum whose last byte is a mapping's last byte (the next page PROT_NONE): the header
/// read stays inside the image: no 4-byte load at a short datum.
#[test]
fn a_short_datum_at_a_page_edge_reads_no_byte_past_its_image() {
    let (ir, f) = ir();
    let codes = [("tpde", gravity_backend::mapped(&ir, f).unwrap_or_else(|e| panic!("tpde: {}", e.message()))), ("interp", gravity_backend::interp(ir.clone(), f).unwrap())];
    // SAFETY: a private anonymous two-page mapping, the second page made inaccessible; unmapped below.
    let (base, page) = unsafe {
        let page = getpagesize() as usize;
        let map_anon = if cfg!(target_os = "macos") { 0x1000 } else { 0x20 };
        let base = mmap(core::ptr::null_mut(), 2 * page, 3, 0x02 | map_anon, -1, 0);
        assert!(!base.is_null() && base as isize != -1, "mmap");
        assert_eq!(mprotect(base.add(page), page, 0), 0, "mprotect");
        (base, page)
    };
    for len in 0..=2usize {
        let bytes: Vec<u8> = (0..len).map(|i| 0x61 + i as u8).collect();
        let n = len + 1;
        // SAFETY: the image's `n` bytes end at the first page's last byte.
        let img = unsafe {
            let at = base.add(page - n);
            *at = ((n as u8) << 1) | 1;
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), at.add(1), len);
            core::slice::from_raw_parts(at, n)
        };
        for (arm, code) in &codes {
            assert_eq!(run(code, img), (1, len as u64, 0), "{arm} len {len}");
        }
    }
    // SAFETY: the mapping made above; no image outlives it.
    assert_eq!(unsafe { munmap(base, 2 * page) }, 0);
}
