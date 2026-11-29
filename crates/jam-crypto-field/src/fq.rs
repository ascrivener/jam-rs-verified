//! 𝔽_q: the base field of BLS12-381 (jam-lean `JamCrypto.Fq`). 6 limbs, Montgomery form with
//! $R = 2^{384}$.

use crate::mont::{self, Modulus};

/// A field element: the limbs of $x \cdot R \bmod p$ (always below $p$).
#[derive(Clone, Copy)]
pub struct Fq {
    pub l: [u64; 6],
}

/// The modulus and its Montgomery constants.
pub const FQ: Modulus<6> = Modulus {
    p: [0xb9feffffffffaaab, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a],
    ninv: 0x89f3fffcfffcfffd,
    r1: [0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba, 0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493],
    r2: [0xf4df1f341c341746, 0x0a76e6a609d104f1, 0x8de5476c4c95b6d5, 0x67eb88a9939d83c0, 0x9a793e85b519952d, 0x11988fe592cae3aa],
};

/// $p - 2$, the exponent of Fermat inversion.
pub const P_MINUS_2: [u64; 6] = [0xb9feffffffffaaa9, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a];

/// 0.
pub const ZERO: Fq = Fq { l: [0u64; 6] };

/// 1.
pub const ONE: Fq = Fq { l: [0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba, 0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493] };

pub fn add(a: &Fq, b: &Fq) -> Fq {
    Fq { l: mont::add(&FQ, &a.l, &b.l) }
}

pub fn sub(a: &Fq, b: &Fq) -> Fq {
    Fq { l: mont::sub(&FQ, &a.l, &b.l) }
}

pub fn neg(a: &Fq) -> Fq {
    Fq { l: mont::neg(&FQ, &a.l) }
}

pub fn mul(a: &Fq, b: &Fq) -> Fq {
    Fq { l: mont::mul(&FQ, &a.l, &b.l) }
}

pub fn sq(a: &Fq) -> Fq {
    Fq { l: mont::sq(&FQ, &a.l) }
}

pub fn eq(a: &Fq, b: &Fq) -> bool {
    mont::eq(&a.l, &b.l)
}

pub fn is_zero(a: &Fq) -> bool {
    mont::is_zero(&a.l)
}

/// $x^e$ for the integer $e$ given as limbs (jam-lean `powMod x e p`).
pub fn pow(a: &Fq, e: &[u64; 6]) -> Fq {
    Fq { l: mont::pow(&FQ, &a.l, e) }
}

/// $x^{-1}$ by Fermat, $x^{p-2}$; 0 for 0 (jam-lean `Modular.invMod`).
pub fn inv(a: &Fq) -> Fq {
    pow(a, &P_MINUS_2)
}

/// $x^{-1}$ as jam-lean's `Fq.inv` computes it (`Field.invMod`, the extended Euclidean algorithm);
/// 0 for 0. Equal to `inv` on every element, but proved against jam-lean's own definition.
pub fn inv_euclid(a: &Fq) -> Fq {
    Fq { l: mont::inv_euclid(&FQ, &a.l) }
}

/// The element of value $a$, for the integer $a < p$ given as limbs.
pub fn from_int(a: &[u64; 6]) -> Fq {
    Fq { l: mont::from_int(&FQ, a) }
}

/// The integer (limbs, below $p$) an element stands for.
pub fn to_int(a: &Fq) -> [u64; 6] {
    mont::to_int(&FQ, &a.l)
}

/// The element of the small integer `v`.
pub fn from_u64(v: u64) -> Fq {
    let mut a = [0u64; 6];
    a[0] = v;
    from_int(&a)
}

/// The element whose value is the 48-octet little-endian integer at `bs[off..]`, if it is below $p$.
/// Requires `off + 48 <= bs.len()`.
pub fn from_le_checked(bs: &[u8], off: usize) -> Option<Fq> {
    let a: [u64; 6] = mont::limbs_from_le(bs, off);
    if mont::is_canonical(&FQ, &a) {
        Some(from_int(&a))
    } else {
        None
    }
}

/// The 48-octet little-endian encoding of the value.
pub fn to_le(a: &Fq) -> [u8; 48] {
    let mut out = [0u8; 48];
    mont::limbs_to_le(&to_int(a), &mut out, 0);
    out
}

/// 0 (a function, so that other crates do not name the constant; see CLAUDE.md).
pub fn zero() -> Fq {
    ZERO
}

/// 1.
pub fn one() -> Fq {
    ONE
}

/// $(P - 1)/2$ (limbs).
pub const HALF: [u64; 6] = [0xdcff7fffffffd555, 0x0f55ffff58a9ffff, 0xb39869507b587b12, 0xb23ba5c279c2895f, 0x258dd3db21a5d66b, 0x0d0088f51cbff34d];

/// $(P + 1)/4$ (limbs): the square-root exponent ($P \equiv 3 \bmod 4$).
pub const SQRT_EXP: [u64; 6] = [0xee7fbfffffffeaab, 0x07aaffffac54ffff, 0xd9cc34a83dac3d89, 0xd91dd2e13ce144af, 0x92c6e9ed90d2eb35, 0x0680447a8e5ff9a6];

/// The value exceeds $(P - 1)/2$ (the zcash "lexicographically largest" flag).
pub fn gt_half(a: &Fq) -> bool {
    crate::limbs::lt_n(&HALF, &to_int(a))
}

/// $x^{(P+1)/4}$, the candidate square root (jam-lean `Field.powMod x ((P + 1) / 4) P`).
pub fn sqrt_candidate(a: &Fq) -> Fq {
    pow(a, &SQRT_EXP)
}

/// The element whose value is the 48-octet big-endian integer at `bs[off..]`, if it is below $P$.
/// Requires `off + 48 <= bs.len()`.
pub fn from_be_checked(bs: &[u8], off: usize) -> Option<Fq> {
    let a: [u64; 6] = mont::limbs_from_be(bs, off);
    if mont::is_canonical(&FQ, &a) {
        Some(from_int(&a))
    } else {
        None
    }
}

/// The 48-octet big-endian encoding of the value.
pub fn to_be(a: &Fq) -> [u8; 48] {
    let le = to_le(a);
    let mut out = [0u8; 48];
    let mut i = 0;
    while i < 48 {
        out[i] = le[47 - i];
        i += 1;
    }
    out
}

/// The plain integer `a` (limbs) is below $P$.
pub fn is_canonical(a: &[u64; 6]) -> bool {
    mont::is_canonical(&FQ, a)
}
