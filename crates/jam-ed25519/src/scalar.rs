//! Scalars modulo the group order $L = 2^{252} + 27742317777372353535851937790883648493$, as plain
//! (not Montgomery) integers on 4 little-endian 64-bit limbs.

use jam_crypto_field::limbs;
use jam_crypto_field::mont;

/// $L$.
pub const L: [u64; 4] = [0x5812631a5cf5d3ed, 0x14def9dea2f79cd6, 0, 0x1000000000000000];

/// The cofactor 8.
pub const EIGHT: [u64; 4] = [8, 0, 0, 0];

/// The integer in octets `off .. off + 32` of `bs` (little-endian). Requires `off + 32 <= bs.len()`.
pub fn from_le_at(bs: &[u8], off: usize) -> [u64; 4] {
    mont::limbs_from_le(bs, off)
}

/// $s < L$.
pub fn is_reduced(s: &[u64; 4]) -> bool {
    limbs::lt_n(s, &L)
}

/// The 64-octet little-endian integer `h` modulo $L$ (jam-lean `leToNat h % L`), by Horner's rule
/// over the bits from the most significant: $a \gets 2a + b \bmod L$.
pub fn reduce_digest(h: &[u8; 64]) -> [u64; 4] {
    let one: [u64; 4] = [1, 0, 0, 0];
    let mut acc = [0u64; 4];
    let mut i = 0;
    while i < 64 {
        let byte = h[63 - i];
        let mut j = 0;
        while j < 8 {
            acc = limbs::add_mod(&acc, &acc, &L);
            if (byte >> (7 - j)) % 2 == 1 {
                acc = limbs::add_mod(&acc, &one, &L);
            }
            j += 1;
        }
        i += 1;
    }
    acc
}
