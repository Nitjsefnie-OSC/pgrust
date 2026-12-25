//! The 128-bit cross-part identity of a dictionary value: a keyed fingerprint of the entry bytes under one seed per
//! process (`install`; never persisted, never compared across processes). On a CPU with AES-NI it is a CBC-MAC of four
//! AES rounds a 16-byte block (`aes128`: about 5 instructions a block), elsewhere SipHash-2-4-128 (ClickHouse's
//! `uniqExact`, SQE's `entry_fp128`; about 45 a word). Every image of a process is one function's: `install` picks it.
//! Collision odds at n groups: SipHash about n² / 2^129; four AES rounds let no difference through with odds above
//! about 2^-110, so about n² / 2^111 a block.
use core::sync::atomic::{AtomicU64, AtomicU8, Ordering};

static SEED: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
/// `aes128`'s start and its four round keys, SipHash's words of the numbers 0..5 under the seed.
#[repr(align(16))]
struct Rounds([AtomicU64; 10]);
static ROUNDS: Rounds = Rounds([const { AtomicU64::new(0) }; 10]);
static STATE: AtomicU8 = AtomicU8::new(0);
const EMPTY: u8 = 0;
const WRITING: u8 = 1;
const READY: u8 = 2;
/// Ready, and the fingerprints are `aes128`'s.
const READY_AES: u8 = 3;

/// Install the process seed once; later calls keep the first seed (they return false).
pub fn install(k0: u64, k1: u64) -> bool {
    if STATE.compare_exchange(EMPTY, WRITING, Ordering::AcqRel, Ordering::Acquire).is_err() {
        while STATE.load(Ordering::Acquire) < READY {
            core::hint::spin_loop();
        }
        return false;
    }
    SEED[0].store(k0, Ordering::Relaxed);
    SEED[1].store(k1, Ordering::Relaxed);
    for i in 0..5 {
        let w = siphash128(k0, k1, &[i as u8]);
        ROUNDS.0[2 * i].store(w[0], Ordering::Relaxed);
        ROUNDS.0[2 * i + 1].store(w[1], Ordering::Relaxed);
    }
    #[cfg(target_arch = "x86_64")]
    let aes = core::arch::x86_64::__cpuid(1).ecx >> 25 & 1 == 1; // CPUID.01H:ECX.AESNI
    #[cfg(not(target_arch = "x86_64"))]
    let aes = false;
    STATE.store(if aes { READY_AES } else { READY }, Ordering::Release);
    true
}

/// The installed seed, `None` before `install`.
#[inline]
pub fn seed() -> Option<(u64, u64)> {
    if STATE.load(Ordering::Acquire) < READY {
        return None;
    }
    Some((SEED[0].load(Ordering::Relaxed), SEED[1].load(Ordering::Relaxed)))
}

/// The fingerprint of `b` under the process seed as `[lo, hi]`; `None` before `install`.
#[inline]
pub fn fp128(b: &[u8]) -> Option<[u64; 2]> {
    Some(keys()?.fp_bytes(b))
}

/// The process seed held by a caller fingerprinting many byte strings (a verbatim part's rows).
#[derive(Clone, Copy, Debug)]
pub struct Keys {
    k0: u64,
    k1: u64,
    aes: bool,
}

/// The installed seed as `Keys`, `None` before `install`.
#[inline]
pub fn keys() -> Option<Keys> {
    let (k0, k1) = seed()?;
    Some(Keys { k0, k1, aes: STATE.load(Ordering::Relaxed) == READY_AES })
}

impl Keys {
    /// The fingerprint of `b`: what an `Fp128` table holds for a dictionary entry of the same bytes.
    #[inline]
    pub fn fp_bytes(&self, b: &[u8]) -> [u64; 2] {
        #[cfg(target_arch = "x86_64")]
        if self.aes {
            // SAFETY: `install` found AES-NI and wrote the round keys before the state `keys` read.
            return unsafe { aes128(b) };
        }
        siphash128(self.k0, self.k1, b)
    }
}

/// The canonical text key image's inline bound (textkeys step 3, lowerv4 road `key.canon`): a payload of at most this many
/// bytes is its own image.
pub const INLINE_BYTES: usize = 15;
/// The canonical image's one flag bit, bit 63 of its second word: clear, the inline form; set, the hashed form.
pub const HASHED: u64 = 1 << 63;

/// The canonical text key image of a payload of at most `INLINE_BYTES` bytes (`b`; longer is a caller's bug, checked in
/// debug builds): bytes 0..8 and 8.. as little-endian words, zero above them, the length in the second word's bits
/// 56..60, bit 63 clear. Equal images are equal payloads.
#[inline]
pub fn canon_inline(b: &[u8]) -> [u64; 2] {
    debug_assert!(b.len() <= INLINE_BYTES);
    let mut w = [0u8; 16];
    w[..b.len()].copy_from_slice(b);
    let (x, y) = w.split_at(8);
    let word = |v: &[u8]| v.iter().rev().fold(0u64, |a, &c| a << 8 | c as u64);
    [word(x), word(y) | (b.len() as u64) << 56]
}

/// The canonical text key image of payload `b` whose Fp128 is `fp` (read only past `INLINE_BYTES` bytes): the inline form,
/// else `fp` with `HASHED` set (its other 127 bits). The one constructor every source's image is (a dictionary's image
/// table derives each entry's from its bytes and its Fp128 entry: no second hash).
#[inline]
pub fn canon_of(b: &[u8], fp: impl FnOnce() -> [u64; 2]) -> [u64; 2] {
    if b.len() <= INLINE_BYTES {
        return canon_inline(b);
    }
    let [lo, hi] = fp();
    [lo, hi | HASHED]
}

impl Keys {
    /// `b`'s canonical text key image (`canon_of`), its Fp128 under this seed.
    #[inline]
    pub fn canon_bytes(&self, b: &[u8]) -> [u64; 2] {
        canon_of(b, || self.fp_bytes(b))
    }
}

#[inline(always)]
fn sip_round(v: &mut [u64; 4]) {
    v[0] = v[0].wrapping_add(v[1]);
    v[1] = v[1].rotate_left(13);
    v[1] ^= v[0];
    v[0] = v[0].rotate_left(32);
    v[2] = v[2].wrapping_add(v[3]);
    v[3] = v[3].rotate_left(16);
    v[3] ^= v[2];
    v[0] = v[0].wrapping_add(v[3]);
    v[3] = v[3].rotate_left(21);
    v[3] ^= v[0];
    v[2] = v[2].wrapping_add(v[1]);
    v[1] = v[1].rotate_left(17);
    v[1] ^= v[2];
    v[2] = v[2].rotate_left(32);
}

/// The CBC-MAC of `b` with four AES rounds as its permutation: every 16 bytes, then the last 16 again where bytes are left
/// over (a shorter `b`: its bytes, which its length tells apart), then the length.
/// # Safety
/// The CPU has AES-NI; `install` has written `ROUNDS`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "aes")]
unsafe fn aes128(b: &[u8]) -> [u64; 2] {
    use core::arch::x86_64::{__m128i, _mm_aesenc_si128, _mm_cvtsi128_si64, _mm_load_si128, _mm_loadu_si128, _mm_set_epi64x, _mm_unpackhi_epi64, _mm_xor_si128};
    // SAFETY: the five 16-byte keys, aligned, written before the caller's acquire.
    let key = |i: usize| unsafe { _mm_load_si128(ROUNDS.0.as_ptr().cast::<__m128i>().add(i)) };
    let mix = |s, x| (1..5).fold(_mm_xor_si128(s, x), |s, i| _mm_aesenc_si128(s, key(i)));
    let n = b.len();
    let (blocks, rest) = b.as_chunks::<16>();
    // SAFETY: 16 readable bytes.
    let load = |p: *const u8| unsafe { _mm_loadu_si128(p.cast()) };
    let mut s = blocks.iter().fold(key(0), |s, x| mix(s, load(x.as_ptr())));
    if !rest.is_empty() {
        let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap()) as i64;
        let half = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap()) as i64;
        let x = match n {
            16.. => load(b[n - 16..].as_ptr()),
            8.. => _mm_set_epi64x(word(n - 8), word(0)),
            4.. => _mm_set_epi64x(0, half(n - 4) << 32 | half(0)),
            _ => _mm_set_epi64x(0, (b[n - 1] as i64) << 16 | (b[n / 2] as i64) << 8 | b[0] as i64),
        };
        s = mix(s, x);
    }
    let s = mix(s, _mm_set_epi64x(0, n as i64));
    [_mm_cvtsi128_si64(s) as u64, _mm_cvtsi128_si64(_mm_unpackhi_epi64(s, s)) as u64]
}

/// SipHash-2-4-128 keyed by `(k0, k1)`: `[lo, hi]` = the reference's 16 output bytes, little-endian.
#[inline]
pub fn siphash128(k0: u64, k1: u64, b: &[u8]) -> [u64; 2] {
    let mut v = [k0 ^ 0x736f_6d65_7073_6575, k1 ^ 0x646f_7261_6e64_6f6d ^ 0xee, k0 ^ 0x6c79_6765_6e65_7261, k1 ^ 0x7465_6462_7974_6573];
    let mut rest = b;
    while rest.len() >= 8 {
        let m = u64::from_le_bytes([rest[0], rest[1], rest[2], rest[3], rest[4], rest[5], rest[6], rest[7]]);
        v[3] ^= m;
        sip_round(&mut v);
        sip_round(&mut v);
        v[0] ^= m;
        rest = &rest[8..];
    }
    let mut m = (b.len() as u64) << 56;
    for (i, &x) in rest.iter().enumerate() {
        m |= (x as u64) << (8 * i);
    }
    v[3] ^= m;
    sip_round(&mut v);
    sip_round(&mut v);
    v[0] ^= m;
    v[2] ^= 0xee;
    for _ in 0..4 {
        sip_round(&mut v);
    }
    let lo = v[0] ^ v[1] ^ v[2] ^ v[3];
    v[1] ^= 0xdd;
    for _ in 0..4 {
        sip_round(&mut v);
    }
    [lo, v[0] ^ v[1] ^ v[2] ^ v[3]]
}
