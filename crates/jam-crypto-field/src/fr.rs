//! 𝔽_r: the scalar field of BLS12-381, which is the base field 𝔽_q of Bandersnatch (jam-lean
//! `JamCrypto.Bandersnatch.q`, `JamCrypto.Fr.R`). 4 limbs, Montgomery form with $R = 2^{256}$.

use crate::mont::{self, Modulus};

/// A field element: the limbs of $x \cdot R \bmod p$ (always below $p$).
#[derive(Clone, Copy)]
pub struct Fr {
    pub l: [u64; 4],
}

/// The modulus and its Montgomery constants.
pub const FR: Modulus<4> = Modulus {
    p: [0xffffffff00000001, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48],
    ninv: 0xfffffffeffffffff,
    r1: [0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f],
    r2: [0xc999e990f3f29c6d, 0x2b6cedcb87925c23, 0x05d314967254398f, 0x0748d9d99f59ff11],
};

/// $p - 2$, the exponent of Fermat inversion.
pub const P_MINUS_2: [u64; 4] = [0xfffffffeffffffff, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48];

/// 0.
pub const ZERO: Fr = Fr { l: [0u64; 4] };

/// 1.
pub const ONE: Fr = Fr { l: [0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f] };

pub fn add(a: &Fr, b: &Fr) -> Fr {
    Fr { l: mont::add(&FR, &a.l, &b.l) }
}

pub fn sub(a: &Fr, b: &Fr) -> Fr {
    Fr { l: mont::sub(&FR, &a.l, &b.l) }
}

pub fn neg(a: &Fr) -> Fr {
    Fr { l: mont::neg(&FR, &a.l) }
}

pub fn mul(a: &Fr, b: &Fr) -> Fr {
    Fr { l: mont::mul(&FR, &a.l, &b.l) }
}

pub fn sq(a: &Fr) -> Fr {
    Fr { l: mont::sq(&FR, &a.l) }
}

pub fn eq(a: &Fr, b: &Fr) -> bool {
    mont::eq(&a.l, &b.l)
}

pub fn is_zero(a: &Fr) -> bool {
    mont::is_zero(&a.l)
}

/// $x^e$ for the integer $e$ given as limbs (jam-lean `powMod x e p`).
pub fn pow(a: &Fr, e: &[u64; 4]) -> Fr {
    Fr { l: mont::pow(&FR, &a.l, e) }
}

/// $x^{-1}$ by Fermat, $x^{p-2}$; 0 for 0 (jam-lean `Modular.invMod`).
pub fn inv(a: &Fr) -> Fr {
    pow(a, &P_MINUS_2)
}

/// $x^{-1}$ as jam-lean's BLS12-381 `Fr.inv` computes it (`Field.invMod`, the extended Euclidean
/// algorithm); 0 for 0. Equal to `inv` on every element, but proved against jam-lean's own definition.
pub fn inv_euclid(a: &Fr) -> Fr {
    Fr { l: mont::inv_euclid(&FR, &a.l) }
}

/// The element of value $a$, for the integer $a < p$ given as limbs.
pub fn from_int(a: &[u64; 4]) -> Fr {
    Fr { l: mont::from_int(&FR, a) }
}

/// The integer (limbs, below $p$) an element stands for.
pub fn to_int(a: &Fr) -> [u64; 4] {
    mont::to_int(&FR, &a.l)
}

/// The element of the small integer `v`.
pub fn from_u64(v: u64) -> Fr {
    let mut a = [0u64; 4];
    a[0] = v;
    from_int(&a)
}

/// The element whose value is the 32-octet little-endian integer at `bs[off..]`, if it is below $p$.
/// Requires `off + 32 <= bs.len()`.
pub fn from_le_checked(bs: &[u8], off: usize) -> Option<Fr> {
    let a: [u64; 4] = mont::limbs_from_le(bs, off);
    if mont::is_canonical(&FR, &a) {
        Some(from_int(&a))
    } else {
        None
    }
}

/// The 32-octet little-endian encoding of the value.
pub fn to_le(a: &Fr) -> [u8; 32] {
    let mut out = [0u8; 32];
    mont::limbs_to_le(&to_int(a), &mut out, 0);
    out
}

/// Tonelli–Shanks for 𝔽_r: $r - 1 = 2^{32} \cdot t$, and 7 is a non-residue (jam-lean
/// `Bandersnatch.sqrt`).
pub const TS: mont::TsParams<4> = mont::TsParams {
    s: 32,
    t: [0xfffe5bfeffffffff, 0x09a1d80553bda402, 0x299d7d483339d808, 0x0000000073eda753],
    t1h: [0x7fff2dff80000000, 0x04d0ec02a9ded201, 0x94cebea4199cec04, 0x0000000039f6d3a9],
    half: [0x7fffffff80000000, 0xa9ded2017fff2dff, 0x199cec0404d0ec02, 0x39f6d3a994cebea4],
    z: [0x0000000efffffff1, 0x17e363d300189c0f, 0xff9c57876f8457b0, 0x351332208fc5a8c4],
};

/// $x$ is a nonzero square (jam-lean `Modular.isSquare x q`).
pub fn is_square(a: &Fr) -> bool {
    mont::is_square(&FR, &a.l, &TS.half)
}

/// A square root (jam-lean `Bandersnatch.sqrt`, Tonelli–Shanks), `None` for a non-square.
pub fn sqrt(a: &Fr) -> Option<Fr> {
    match mont::sqrt_ts(&FR, &TS, &a.l) {
        Some(r) => Some(Fr { l: r }),
        None => None,
    }
}

/// $(r - 1)/2$ as an integer: $x > (r-1)/2$ is the sign of Bandersnatch's point encoding.
pub const HALF: [u64; 4] = [0x7fffffff80000000, 0xa9ded2017fff2dff, 0x199cec0404d0ec02, 0x39f6d3a994cebea4];

/// The integer value of $x$ is greater than $(r - 1) / 2$.
pub fn gt_half(a: &Fr) -> bool {
    crate::limbs::lt_n(&HALF, &to_int(a))
}

/// The integer value of $x$ is odd.
pub fn is_odd(a: &Fr) -> bool {
    to_int(a)[0] % 2 == 1
}

// Functions for the constants, for use from other crates (Aeneas translates a dependency's
// `const` items as fallible calls, which do not match their definitions here).

/// 0.
pub fn zero() -> Fr {
    ZERO
}

/// 1.
pub fn one() -> Fr {
    ONE
}

/// The modulus $p$ as an integer (limbs).
pub fn modulus() -> [u64; 4] {
    FR.p
}
