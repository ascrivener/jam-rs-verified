//! 𝔽_p, $p = 2^{255} - 19$: one more instance of `jam_crypto_field`'s generic Montgomery layer
//! (4 limbs, $R = 2^{256}$, so $R \bmod p = 38$ and $R^2 \bmod p = 1444$).

use jam_crypto_field::mont::{self, Modulus};

/// A field element: the limbs of $x \cdot R \bmod p$ (always below $p$).
#[derive(Clone, Copy)]
pub struct Fe {
    pub l: [u64; 4],
}

/// The modulus and its Montgomery constants.
pub const FE: Modulus<4> = Modulus {
    p: [0xffffffffffffffed, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff],
    ninv: 0x86bca1af286bca1b,
    r1: [38, 0, 0, 0],
    r2: [1444, 0, 0, 0],
};

/// $p - 2$, the exponent of Fermat inversion.
pub const P_MINUS_2: [u64; 4] = [0xffffffffffffffeb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff];

/// $(p + 3) / 8$, the exponent of the square-root candidate (RFC 8032 §5.1.3 step 3).
pub const P_PLUS_3_DIV_8: [u64; 4] = [0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0x0fffffffffffffff];

/// 0.
pub const ZERO: Fe = Fe { l: [0, 0, 0, 0] };

/// 1.
pub const ONE: Fe = Fe { l: [38, 0, 0, 0] };

/// $\sqrt{-1} = 2^{(p-1)/4}$ (jam-lean `Ed25519.sqrtM1`).
pub const SQRT_M1: Fe = Fe { l: [0x3b5807d4fe2bdb04, 0x03f590fdb51be9ed, 0x6d6e16bf336202d1, 0x75776b0bd6c71ba8] };

pub fn add(a: &Fe, b: &Fe) -> Fe {
    Fe { l: mont::add(&FE, &a.l, &b.l) }
}

pub fn sub(a: &Fe, b: &Fe) -> Fe {
    Fe { l: mont::sub(&FE, &a.l, &b.l) }
}

pub fn neg(a: &Fe) -> Fe {
    Fe { l: mont::neg(&FE, &a.l) }
}

pub fn mul(a: &Fe, b: &Fe) -> Fe {
    Fe { l: mont::mul(&FE, &a.l, &b.l) }
}

pub fn sq(a: &Fe) -> Fe {
    Fe { l: mont::sq(&FE, &a.l) }
}

pub fn eq(a: &Fe, b: &Fe) -> bool {
    mont::eq(&a.l, &b.l)
}

pub fn is_zero(a: &Fe) -> bool {
    mont::is_zero(&a.l)
}

/// $x^e$ for the integer $e$ given as limbs (jam-lean `powMod x e p`).
pub fn pow(a: &Fe, e: &[u64; 4]) -> Fe {
    Fe { l: mont::pow(&FE, &a.l, e) }
}

/// $x^{-1}$ by Fermat, $x^{p-2}$; 0 for 0 (jam-lean `Modular.invMod`).
pub fn inv(a: &Fe) -> Fe {
    pow(a, &P_MINUS_2)
}

/// The element of value $a$, for the integer $a < p$ given as limbs.
pub fn from_int(a: &[u64; 4]) -> Fe {
    Fe { l: mont::from_int(&FE, a) }
}

/// The integer (limbs, below $p$) an element stands for.
pub fn to_int(a: &Fe) -> [u64; 4] {
    mont::to_int(&FE, &a.l)
}

/// The integer value of $x$ is odd.
pub fn is_odd(a: &Fe) -> bool {
    to_int(a)[0] % 2 == 1
}
