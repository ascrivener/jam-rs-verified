//! hash_to_curve for Bandersnatch (jam-lean `Thin.expandMessageXmd`, `Thin.hashToCurve`,
//! `Bandersnatch.elligator2`): RFC 9380 expand_message_xmd with SHA-512, two field elements of 48
//! octets each read big-endian mod $q$, the Elligator 2 map, a sum and the cofactor 4.
//! The zero prefix is 48 octets: the reading of the VRF spec's vectors (`Reading.vectors`), which
//! jam-lean's closed model `JAM.crypto` fixes.

use crate::bytes::push_all;
use crate::edwards::{self, Point};
use crate::Sha512;
use jam_crypto_field::fr::{self, Fr};
use jam_crypto_field::limbs;
use jam_crypto_field::mont;

/// $Z_{\text{pad}}$ length under `Reading.vectors`.
pub const Z_PAD: usize = 48;

/// expand_message_xmd (RFC 9380 §5.3.1) with SHA-512 and a zero prefix of `zpad` octets: `len`
/// uniform octets for `msg` under `dst`. As jam-lean, the RFC's bounds on `len` and `dst` are not
/// checked; lengths are taken mod 256 where the RFC encodes them in octets.
pub fn expand_message_xmd<H: Sha512>(zpad: usize, dst: &[u8], msg: &[u8], len: usize) -> Vec<u8> {
    let mut dst_prime: Vec<u8> = Vec::new();
    push_all(&mut dst_prime, dst);
    dst_prime.push((dst.len() % 256) as u8);
    let ell = (len + 63) / 64;
    let mut m0: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < zpad {
        m0.push(0);
        i += 1;
    }
    push_all(&mut m0, msg);
    m0.push((len / 256 % 256) as u8);
    m0.push((len % 256) as u8);
    m0.push(0);
    push_all(&mut m0, &dst_prime);
    let b0 = H::sha512(&m0);
    let mut m1: Vec<u8> = Vec::new();
    push_all(&mut m1, &b0);
    m1.push(1);
    push_all(&mut m1, &dst_prime);
    let mut prev = H::sha512(&m1);
    let mut out: Vec<u8> = Vec::new();
    push_all(&mut out, &prev);
    let mut k = 2;
    while k < ell + 1 {
        let mut mk: Vec<u8> = Vec::new();
        let mut j = 0;
        while j < 64 {
            mk.push(b0[j] ^ prev[j]);
            j += 1;
        }
        mk.push((k % 256) as u8);
        push_all(&mut mk, &dst_prime);
        prev = H::sha512(&mk);
        push_all(&mut out, &prev);
        k += 1;
    }
    let mut res: Vec<u8> = Vec::new();
    let mut j = 0;
    while j < len && j < out.len() {
        res.push(out[j]);
        j += 1;
    }
    res
}

/// $2^{256} \bmod q$ as an element (its Montgomery form is $R^2 \bmod q$).
const TWO_256: Fr = Fr { l: [0xc999e990f3f29c6d, 0x2b6cedcb87925c23, 0x05d314967254398f, 0x0748d9d99f59ff11] };

/// The element $\text{beToNat}(bs[\mathit{off} .. \mathit{off} + 48]) \bmod q$.
/// Requires `off + 48 <= bs.len()`.
pub fn field_from_be48(bs: &[u8], off: usize) -> Fr {
    let hi2: [u64; 2] = mont::limbs_from_be(bs, off);
    let mut lo: [u64; 4] = mont::limbs_from_be(bs, off + 16);
    // lo < 2^256 < 3q: at most two subtractions
    let mut k = 0;
    while k < 2 {
        if !limbs::lt_n(&lo, &fr::modulus()) {
            let (d, _) = limbs::sub_n(&lo, &fr::modulus());
            lo = d;
        }
        k += 1;
    }
    let hi = fr::from_int(&[hi2[0], hi2[1], 0, 0]);
    fr::add(&fr::from_int(&lo), &fr::mul(&hi, &TWO_256))
}

/// arkworks' Montgomery-form constants (jam-lean `Bandersnatch.montB`, `montAoverB`, `oneOverB2`).
pub const MONT_B: Fr = Fr { l: [0x40ecec43d42cb05d, 0x88b85e04a721fff5, 0x758b323623d827fa, 0x3dcb807b250e31ba] };
pub const MONT_A_OVER_B: Fr = Fr { l: [0xd46e7687a3d1639e, 0x127fdb3f56948e5d, 0x5d5ab9a0c60cb91c, 0x52a932a4c638e451] };
pub const ONE_OVER_B2: Fr = Fr { l: [0x6cebd79ce6748705, 0x0d9a9c11a7725c05, 0xca3ab06eaafdb18f, 0x30337696aa4999b7] };
/// $Z = 5$.
pub const ELL2_Z: Fr = Fr { l: [0x0000000afffffff5, 0x66d9f3df00120c0b, 0xcc83b7a7960bb7c5, 0x04c9cf6d363b9de5] };

/// $g(x) = x^3 + j x^2 + x / B^2$.
fn ell2_g(x: &Fr) -> Fr {
    let x2 = fr::sq(x);
    fr::add(&fr::add(&fr::mul(&x2, x), &fr::mul(&MONT_A_OVER_B, &x2)), &fr::mul(x, &ONE_OVER_B2))
}

/// The Elligator 2 map 𝔽_q → curve (jam-lean `Bandersnatch.elligator2`).
pub fn elligator2(u: &Fr) -> Option<Point> {
    let den1 = fr::add(&fr::one(), &fr::mul(&ELL2_Z, &fr::sq(u)));
    // 1 + Z·u² is never 0 (−1/Z is not a square in 𝔽_q; test `elligator2_zero_denominator_unreachable`);
    // the guard mirrors jam-lean's `elligator2`.
    let den = if fr::is_zero(&den1) { fr::one() } else { den1 };
    let x1 = fr::neg(&fr::mul(&MONT_A_OVER_B, &fr::inv(&den)));
    let gx1 = ell2_g(&x1);
    let x2 = fr::sub(&fr::neg(&x1), &MONT_A_OVER_B);
    let odd = fr::is_square(&gx1);
    let x = if odd { x1 } else { x2 };
    let y0 = match fr::sqrt(&ell2_g(&x)) {
        Some(y0) => y0,
        None => return None,
    };
    let y = if fr::is_odd(&y0) != odd { fr::neg(&y0) } else { y0 };
    let s = fr::mul(&x, &MONT_B);
    let t = fr::mul(&y, &MONT_B);
    let tv1 = fr::add(&s, &fr::one());
    let tv2 = fr::mul(&tv1, &t);
    if fr::is_zero(&tv2) {
        return Some(edwards::of_affine(&fr::zero(), &fr::one()));
    }
    let inv = fr::inv(&tv2);
    let ex = fr::mul(&fr::mul(&inv, &tv1), &s);
    let ey = fr::mul(&fr::mul(&inv, &t), &fr::sub(&s, &fr::one()));
    Some(edwards::of_affine(&ex, &ey))
}

/// hash_to_curve of `data` under the suite's DST (`Thin.hashToCurve data .vectors`).
pub fn hash_to_curve<H: Sha512>(data: &[u8]) -> Option<Point> {
    let mut dst: Vec<u8> = Vec::new();
    push_all(&mut dst, &crate::transcript::SUITE_ID);
    dst.push(crate::transcript::TAG_HASH_TO_CURVE);
    let u = expand_message_xmd::<H>(Z_PAD, &dst, data, 96);
    let p0 = match elligator2(&field_from_be48(&u, 0)) {
        Some(p) => p,
        None => return None,
    };
    let p1 = match elligator2(&field_from_be48(&u, 48)) {
        Some(p) => p,
        None => return None,
    };
    let p = edwards::smul(&[4, 0, 0, 0], &edwards::add(&p0, &p1));
    if edwards::valid(&p) {
        Some(p)
    } else {
        None
    }
}
