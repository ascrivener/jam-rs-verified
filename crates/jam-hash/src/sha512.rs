//! SHA-512 (FIPS 180-4), as jam-lean's `JAM.Sha512.hash`.
//!
//! [`compress`] is jam-lean's `compress` (split into [`schedule`] and the 80 rounds of [`round`]),
//! [`pad`] is the padded message `m` of jam-lean's `hash`, and [`sha512`] is `hash`.
//!
//! The `Sha512` trait still lives in `jam-crypto-field`; it moves here, with an implementation by
//! [`sha512`], in a later change. The theorem is about the function, which is what the trait's
//! hypothesis `Bridge.Sha512Refines` constrains.

/// The round constants K₀ … K₇₉ (FIPS 180-4 §4.2.3); jam-lean `K`.
const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

/// The initial hash value H⁽⁰⁾ (FIPS 180-4 §5.3.5); jam-lean `H0`.
const H0: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// Rotate right by `0 < n < 64`; jam-lean `rotr`.
fn rotr(x: u64, n: u32) -> u64 {
    (x >> n) | (x << (64 - n))
}

/// Word `t` of a block: octets `8t .. 8t + 8`, big-endian, assembled as jam-lean's `compress` does
/// (a left fold over the eight octets).
fn word(m: &[u8; 128], t: usize) -> u64 {
    let o = 8 * t;
    let x = m[o] as u64;
    let x = (x << 8) | (m[o + 1] as u64);
    let x = (x << 8) | (m[o + 2] as u64);
    let x = (x << 8) | (m[o + 3] as u64);
    let x = (x << 8) | (m[o + 4] as u64);
    let x = (x << 8) | (m[o + 5] as u64);
    let x = (x << 8) | (m[o + 6] as u64);
    (x << 8) | (m[o + 7] as u64)
}

/// The message schedule W₀ … W₇₉ of a block (FIPS 180-4 §6.4.2 step 1).
fn schedule(m: &[u8; 128]) -> [u64; 80] {
    let mut w = [0u64; 80];
    let mut t: usize = 0;
    while t < 16 {
        w[t] = word(m, t);
        t += 1;
    }
    while t < 80 {
        let s0 = rotr(w[t - 15], 1) ^ rotr(w[t - 15], 8) ^ (w[t - 15] >> 7);
        let s1 = rotr(w[t - 2], 19) ^ rotr(w[t - 2], 61) ^ (w[t - 2] >> 6);
        w[t] = w[t - 16]
            .wrapping_add(s0)
            .wrapping_add(w[t - 7])
            .wrapping_add(s1);
        t += 1;
    }
    w
}

/// One of the 80 rounds on the working variables `s = [a, b, c, d, e, f, g, h]`, with round
/// constant `k` and schedule word `w`.
fn round(s: &[u64; 8], k: u64, w: u64) -> [u64; 8] {
    let a = s[0];
    let e = s[4];
    let big_s1 = rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41);
    let ch = (e & s[5]) ^ (!e & s[6]);
    let t1 = s[7]
        .wrapping_add(big_s1)
        .wrapping_add(ch)
        .wrapping_add(k)
        .wrapping_add(w);
    let big_s0 = rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39);
    let maj = (a & s[1]) ^ (a & s[2]) ^ (s[1] & s[2]);
    let t2 = big_s0.wrapping_add(maj);
    [t1.wrapping_add(t2), a, s[1], s[2], s[3].wrapping_add(t1), e, s[5], s[6]]
}

/// The compression function on a 128-octet block; jam-lean `compress`.
fn compress(h: &[u64; 8], m: &[u8; 128]) -> [u64; 8] {
    let w = schedule(m);
    let mut s = *h;
    let mut t: usize = 0;
    while t < 80 {
        s = round(&s, K[t], w[t]);
        t += 1;
    }
    [
        h[0].wrapping_add(s[0]),
        h[1].wrapping_add(s[1]),
        h[2].wrapping_add(s[2]),
        h[3].wrapping_add(s[3]),
        h[4].wrapping_add(s[4]),
        h[5].wrapping_add(s[5]),
        h[6].wrapping_add(s[6]),
        h[7].wrapping_add(s[7]),
    ]
}

/// Octets `lo .. lo + 128` of `msg`, which must lie inside it.
fn full_block(msg: &[u8], lo: usize) -> [u8; 128] {
    let mut b = [0u8; 128];
    let mut j: usize = 0;
    while j < 128 {
        b[j] = msg[lo + j];
        j += 1;
    }
    b
}

/// The padded tail (FIPS 180-4 §5.1.2): the `rest < 128` octets of `msg` from `lo`, then `0x80`,
/// zeros, and `E₁₆(8·|msg|)` big-endian, ending one or two blocks in; jam-lean's padded message
/// `m` from octet `lo` on. Returns the buffer and its number of blocks.
fn tail(msg: &[u8], lo: usize) -> ([u8; 256], usize) {
    let mut b = [0u8; 256];
    let rest = msg.len() - lo;
    let mut j: usize = 0;
    while j < rest {
        b[j] = msg[lo + j];
        j += 1;
    }
    b[rest] = 0x80;
    let blocks = if rest + 17 <= 128 { 1 } else { 2 };
    let end = 128 * blocks;
    // 8·|msg| as a 128-bit big-endian number: high word |msg| >> 61, low word |msg| << 3 (mod 2^64).
    let len = msg.len() as u64;
    let hi = len >> 61;
    let lo_bits = len << 3;
    let mut k: usize = 0;
    while k < 8 {
        b[end - 16 + k] = (hi >> (8 * (7 - k))) as u8;
        b[end - 8 + k] = (lo_bits >> (8 * (7 - k))) as u8;
        k += 1;
    }
    (b, blocks)
}

/// Octets `128 i .. 128 i + 128` of the tail buffer.
fn tail_block(b: &[u8; 256], i: usize) -> [u8; 128] {
    let mut c = [0u8; 128];
    let mut j: usize = 0;
    while j < 128 {
        c[j] = b[128 * i + j];
        j += 1;
    }
    c
}

/// SHA-512 of `msg`; jam-lean `JAM.Sha512.hash`. The message's full blocks are compressed in
/// place, then the one or two blocks of the padded tail; no copy of the message is made, so nothing
/// overflows for any slice.
pub fn sha512(msg: &[u8]) -> [u8; 64] {
    let full = msg.len() / 128;
    let mut h = H0;
    let mut i: usize = 0;
    while i < full {
        let b = full_block(msg, 128 * i);
        h = compress(&h, &b);
        i += 1;
    }
    let (t, blocks) = tail(msg, 128 * full);
    let mut i: usize = 0;
    while i < blocks {
        let c = tail_block(&t, i);
        h = compress(&h, &c);
        i += 1;
    }
    let mut out = [0u8; 64];
    let mut k: usize = 0;
    while k < 64 {
        out[k] = (h[k / 8] >> (8 * (7 - k % 8))) as u8;
        k += 1;
    }
    out
}

/// The proved SHA-512.
pub struct Sha512Impl;

impl crate::Sha512 for Sha512Impl {
    fn sha512(m: &[u8]) -> [u8; 64] {
        sha512(m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        let mut s = String::new();
        for x in b {
            s.push_str(&format!("{:02x}", x));
        }
        s
    }

    /// FIPS 180-4 examples (one-block "abc", two-block 112-octet message) and the empty message.
    /// The 112-octet message pads into two blocks (rest + 17 > 128).
    #[test]
    fn known_answers() {
        assert_eq!(
            hex(&sha512(b"abc")),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        );
        assert_eq!(
            hex(&sha512(b"")),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );
        assert_eq!(
            hex(&sha512(b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn\
                          hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")),
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
             501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
        );
        // One million 'a's (FIPS 180-4 example), crossing many full blocks.
        let a = vec![b'a'; 1_000_000];
        assert_eq!(
            hex(&sha512(&a)),
            "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb\
             de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
        );
    }

    /// Mutation triage: messages whose padding ends exactly before the length field (111 and 239
    /// octets mod 128 leave one octet for 0x80), against Python's `hashlib.sha512`; message octet i
    /// is (7i + 3) mod 251.
    #[test]
    fn padding_up_to_the_length_field() {
        let msg = |n: usize| -> Vec<u8> { (0..n).map(|i| ((i * 7 + 3) % 251) as u8).collect() };
        assert_eq!(
            hex(&sha512(&msg(111))),
            "0ef0e383d1e3b7f1e7477f27d7d62a25b3d637c42b509c96f230889cc05cade8\
             7cb595834c2f3cccd4c842221251636e3ef6c8b57ee0656e5352a9e968044ab7"
        );
        assert_eq!(
            hex(&sha512(&msg(239))),
            "f8373d2604653212ce9f3d459ec15a1a6a90dc298270e5534e1a10b764ff554c\
             d26ff0bc636e5f7d618ebadf2f045714d0291a7a8ee3cc0f33bcc82fdfe5e5f6"
        );
    }
}
