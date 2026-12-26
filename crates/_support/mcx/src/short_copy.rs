/// `copy_nonoverlapping`, up to 64 bytes without a call: a length between two powers of two is two loads and two stores that
/// overlap. For a datum's bytes, most of which are fewer than a call of `memcpy` costs.
/// # Safety
/// As `core::ptr::copy_nonoverlapping`.
#[inline(always)]
pub unsafe fn copy_short(src: *const u8, dst: *mut u8, n: usize) {
    #[inline(always)]
    unsafe fn ends<T: Copy>(src: *const u8, dst: *mut u8, n: usize) {
        let last = n - core::mem::size_of::<T>();
        let (a, b) = (src.cast::<T>().read_unaligned(), src.add(last).cast::<T>().read_unaligned());
        dst.cast::<T>().write_unaligned(a);
        dst.add(last).cast::<T>().write_unaligned(b);
    }
    match n {
        8..=16 => ends::<u64>(src, dst, n),
        17..=32 => ends::<u128>(src, dst, n),
        33..=64 => ends::<[u128; 2]>(src, dst, n),
        4..=7 => ends::<u32>(src, dst, n),
        _ => core::ptr::copy_nonoverlapping(src, dst, n),
    }
}

#[cfg(test)]
mod tests {
    use super::copy_short;

    #[test]
    fn every_short_length_is_copied_and_no_byte_beside_it() {
        let src: [u8; 80] = core::array::from_fn(|i| i as u8 + 1);
        for n in 0..=72 {
            for at in 0..4 {
                let mut dst = [0u8; 80];
                // SAFETY: both arrays hold `at + n` bytes.
                unsafe { copy_short(src.as_ptr().add(at), dst.as_mut_ptr().add(at), n) };
                for (i, &b) in dst.iter().enumerate() {
                    assert_eq!(b, if (at..at + n).contains(&i) { src[i] } else { 0 }, "{n} bytes at {at}, byte {i}");
                }
            }
        }
    }
}
