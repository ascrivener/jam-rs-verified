//! Shared helpers of the differential tests: a reproducible generator and text formats.

use std::fmt::Write as _;

/// A fixed-seed 64-bit LCG (Knuth's MMIX constants), so the cases are reproducible.
pub struct Lcg(pub u64);
impl Lcg {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    /// A value whose bit length is spread over 0..=64, so small and large values both occur.
    pub fn spread(&mut self) -> u64 {
        let x = self.next();
        match self.next() % 65 {
            64 => 0,
            s => x >> s,
        }
    }
}

/// Octets in hex; `-` for none.
pub fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    let mut s = String::with_capacity(2 * bytes.len());
    for b in bytes {
        write!(s, "{b:02x}").unwrap();
    }
    s
}

/// Comma-separated decimals; `-` for none.
pub fn nums(xs: &[u32]) -> String {
    if xs.is_empty() {
        return "-".to_string();
    }
    let v: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    v.join(",")
}
