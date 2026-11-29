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
