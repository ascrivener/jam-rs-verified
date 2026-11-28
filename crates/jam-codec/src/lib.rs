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

/// $\mathcal{E}$ (GP (C), general natural-number serialization) on $\mathbb{N}_{2^{64}}$: appends
/// $[2^8 - 2^{8-l} + \lfloor x / 2^{8l} \rfloor] \frown \mathcal{E}_l(x \bmod 2^{8l})$ for the `l < 8` with
/// $2^{7l} \le x < 2^{7(l+1)}$ (`l = 0` for `x = 0`), or $[255] \frown \mathcal{E}_8(x)$ if $x \ge 2^{56}$.
///
/// Refines `JAM.Codec.nat x` (= `PVM.Blob.encodeNat x`).
pub fn encode_nat(x: u64, out: &mut Vec<u8>) {
    let mut l: usize = 0;
    while l < 8 && x >= (1u64 << (7 * (l + 1))) {
        l += 1;
    }
    if l == 8 {
        out.push(0xff);
        encode_fixed(8, x, out);
    } else {
        let prefix = (256u64 - (256u64 >> l)) + (x >> (8 * l));
        out.push(prefix as u8);
        encode_fixed(l, x & ((1u64 << (8 * l)) - 1), out);
    }
}

/// $\mathcal{E}(\updownarrow b)$ for an octet string (GP (C), discriminator encoding): the length, then
/// the octets.
///
/// Refines `JAM.Codec.var b`.
pub fn encode_var(b: &[u8], out: &mut Vec<u8>) {
    encode_nat(b.len() as u64, out);
    out.extend_from_slice(b);
}

/// A type with a serialization: the element type `T` of $\mathcal{E}([x_0, x_1, \dots])$.
pub trait Encode {
    /// Appends the encoding of `self` to `out`.
    fn encode(&self, out: &mut Vec<u8>);
}

/// $\mathcal{E}([x_0, x_1, \dots]) = \mathcal{E}(x_0) \frown \mathcal{E}(x_1) \frown \dots$ (GP (C), sequence
/// encoding, no length prefix).
///
/// Refines `JAM.Codec.seq e xs` when `T::encode` refines `e`.
pub fn encode_seq<T: Encode>(xs: &[T], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < xs.len() {
        xs[i].encode(out);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow[x_0, x_1, \dots])$: the length, then the sequence.
///
/// Refines `JAM.Codec.varSeq e xs` when `T::encode` refines `e`.
pub fn encode_var_seq<T: Encode>(xs: &[T], out: &mut Vec<u8>) {
    encode_nat(xs.len() as u64, out);
    encode_seq(xs, out);
}

/// $\mathcal{E}_4$ on `u32`, the fixed-width encoding of a 32-bit natural.
impl Encode for u32 {
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(4, *self as u64, out)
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

    fn nat(x: u64) -> Vec<u8> {
        let mut v = Vec::new();
        encode_nat(x, &mut v);
        v
    }

    /// Independent reference straight from the paper's definition, in u128 to avoid overflow.
    fn nat_ref(x: u64) -> Vec<u8> {
        let x = x as u128;
        if x == 0 {
            return vec![0];
        }
        for l in 0..8u32 {
            if (1u128 << (7 * l)) <= x && x < (1u128 << (7 * (l + 1))) {
                let mut v = vec![(256 - (1u128 << (8 - l)) + (x >> (8 * l))) as u8];
                for k in 0..l {
                    v.push(((x >> (8 * k)) & 0xff) as u8);
                }
                return v;
            }
        }
        let mut v = vec![255];
        for k in 0..8 {
            v.push(((x >> (8 * k)) & 0xff) as u8);
        }
        v
    }

    #[test]
    fn nat_examples() {
        assert_eq!(nat(0), vec![0]);
        assert_eq!(nat(127), vec![127]);
        assert_eq!(nat(128), vec![0x80, 0x80]);
        assert_eq!(nat(0x3fff), vec![0xbf, 0xff]);
        assert_eq!(nat(0x4000), vec![0xc0, 0x00, 0x40]);
        assert_eq!(nat(u64::MAX), vec![0xff; 9]);
    }

    #[test]
    fn nat_matches_reference() {
        for k in 0..64 {
            for d in [0u64, 1, 2] {
                let a = (1u64 << k).wrapping_sub(d);
                let b = (1u64 << k).wrapping_add(d);
                assert_eq!(nat(a), nat_ref(a));
                assert_eq!(nat(b), nat_ref(b));
            }
        }
        let mut x: u64 = 0;
        for _ in 0..100_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x % 64);
            assert_eq!(nat(y), nat_ref(y));
        }
    }

    #[test]
    fn var_and_seq() {
        let mut v = Vec::new();
        encode_var(&[9; 200], &mut v);
        assert_eq!(&v[..2], &[0x80, 200]);
        assert_eq!(v.len(), 202);
        let mut v = Vec::new();
        encode_seq(&[1u32, 0x01020304], &mut v);
        assert_eq!(v, vec![1, 0, 0, 0, 4, 3, 2, 1]);
        let mut v = Vec::new();
        encode_var_seq(&[1u32, 0x01020304], &mut v);
        assert_eq!(v, vec![2, 1, 0, 0, 0, 4, 3, 2, 1]);
        let mut v = vec![7];
        encode_var_seq::<u32>(&[], &mut v);
        assert_eq!(v, vec![7, 0]);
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
