//! Small octet-sequence helpers (plain loops, no `extend_from_slice`).

/// Appends the octets of `s` to `v`.
pub fn push_all(v: &mut Vec<u8>, s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        v.push(s[i]);
        i += 1;
    }
}

/// Appends the 8-octet little-endian encoding of `n` (enc_64).
pub fn push_u64_le(v: &mut Vec<u8>, n: u64) {
    let mut w = n;
    let mut i = 0;
    while i < 8 {
        v.push((w % 256) as u8);
        w /= 256;
        i += 1;
    }
}
