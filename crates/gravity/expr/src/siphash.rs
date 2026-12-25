//! The payload of a by-reference datum as IR over its header (lower.md §15.11), so a heap row's text key meets a code
//! lane's: its fingerprint is `gravity_dict::fp::fp128` of these bytes.
use gravity_ir::builder::FunctionBuilder;
use gravity_ir::{ConvOp, IntBinOp, IntCond, Type, Value};

/// A by-reference datum's payload: `ptr` / `len` of its bytes; `bad` nonzero for a compressed or external image.
#[derive(Clone, Copy, Debug)]
pub struct Varlena {
    pub ptr: Value,
    pub len: Value,
    pub bad: Value,
}

/// The varlena header at `datum`: a 1-byte or an uncompressed 4-byte header gives the bytes; a compressed
/// inline image or a TOAST pointer (`0x01`) sets `bad` and a zero length (the caller refuses the window).
pub fn varlena(b: &mut FunctionBuilder<'_>, datum: Value) -> Varlena {
    let b0 = b.load(Type::I8, datum, 0);
    let b0 = b.conv(ConvOp::Zext, Type::I64, b0);
    let one = b.iconst(Type::I64, 1);
    let zero = b.iconst(Type::I64, 0);
    let low = b.int_bin(IntBinOp::And, b0, one);
    let is1 = b.icmp(IntCond::Ne, low, zero);
    let sh = b.int_bin(IntBinOp::Ushr, b0, one);
    let m7 = b.iconst(Type::I64, 0x7f);
    let l1 = b.int_bin(IntBinOp::And, sh, m7);
    let len1 = b.int_bin(IntBinOp::Sub, l1, one);
    let bad1b = b.icmp(IntCond::Eq, b0, one);
    let bad1 = b.conv(ConvOp::Zext, Type::I64, bad1b);
    // the 4-byte header is read only behind the 1-byte test: a short datum may end a mapping
    let l_four = b.create_block(&[]);
    let l_out = b.create_block(&[Type::I64, Type::I64, Type::I64]);
    b.cond_br(is1, (l_out, &[one, len1, bad1]), (l_four, &[]));

    b.switch_to(l_four);
    let two = b.iconst(Type::I64, 2);
    let four = b.iconst(Type::I64, 4);
    let w = b.load_unaligned(Type::I32, datum, 0);
    let w = b.conv(ConvOp::Zext, Type::I64, w);
    let l4 = b.int_bin(IntBinOp::Ushr, w, two);
    let len4 = b.int_bin(IntBinOp::Sub, l4, four);
    let c4 = b.int_bin(IntBinOp::And, w, two);
    let bad4b = b.icmp(IntCond::Ne, c4, zero);
    let bad4 = b.conv(ConvOp::Zext, Type::I64, bad4b);
    b.br(l_out, &[four, len4, bad4]);

    b.switch_to(l_out);
    let p = b.block_params(l_out);
    let (off, lenv, bad) = (p[0], p[1], p[2]);
    let isbad = b.icmp(IntCond::Ne, bad, zero);
    let len = b.select(isbad, zero, lenv);
    let ptr = b.ptr_add(datum, off, 1, 0);
    Varlena { ptr, len, bad }
}
