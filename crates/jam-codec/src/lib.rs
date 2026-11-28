//! The serialization codec of the Gray Paper v0.8.1, Appendix C, written in the subset of Rust
//! that Aeneas translates. Each function is proved equal to its jam-lean definition in
//! `lean/Refines/JamCodec.lean`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, output appended to a `&mut Vec<u8>`.

/// $\mathcal{E}_l$ (GP (C), fixed-length integer encoding): appends the `l` low octets of `x`,
/// little-endian. For `l > 8` the extra octets are 0, as $x < 2^{64}$.
///
/// Refines `JAM.Codec.fixed l x` (= `PVM.Num.encodeLE l x`).
pub fn encode_fixed(l: usize, x: u64, out: &mut Vec<u8>) {
    let mut v = x;
    let mut i = 0;
    while i < l {
        out.push((v & 0xff) as u8);
        v >>= 8;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixed(l: usize, x: u64) -> Vec<u8> {
        let mut v = Vec::new();
        encode_fixed(l, x, &mut v);
        v
    }

    #[test]
    fn fixed_examples() {
        assert_eq!(fixed(0, 0x1234), Vec::<u8>::new());
        assert_eq!(fixed(1, 0x1234), vec![0x34]);
        assert_eq!(fixed(2, 0x1234), vec![0x34, 0x12]);
        assert_eq!(fixed(4, 0x0102_0304), vec![4, 3, 2, 1]);
        assert_eq!(fixed(8, u64::MAX), vec![0xff; 8]);
        assert_eq!(fixed(10, 0x0102), vec![2, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn fixed_appends() {
        let mut v = vec![9, 9];
        encode_fixed(3, 0x0a0b0c, &mut v);
        assert_eq!(v, vec![9, 9, 0x0c, 0x0b, 0x0a]);
    }

    #[test]
    fn fixed_matches_reference() {
        // Independent reference from the paper: octet k is floor(x / 256^k) mod 256.
        let mut x: u64 = 1;
        for _ in 0..10_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x % 64);
            for l in 0..12usize {
                let r: Vec<u8> = (0..l)
                    .map(|k| ((y as u128 >> (8 * k as u32)) & 0xff) as u8)
                    .collect();
                assert_eq!(fixed(l, y), r);
            }
        }
    }
}
