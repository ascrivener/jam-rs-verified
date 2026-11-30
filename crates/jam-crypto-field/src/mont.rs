//! Field arithmetic in Montgomery form, generic over the limb count `N`.
//!
//! An element $x \in \mathbb{F}_p$ is held as the limbs of $x \cdot R \bmod p$, $R = 2^{64N}$.
//! Every function takes and returns reduced limbs (value below $p$).

use crate::limbs::{self, add_mod, eq_n, lt_n, mont_mul, sub_mod};

/// A modulus and its Montgomery constants.
pub struct Modulus<const N: usize> {
    /// $p$ (odd, below $R$).
    pub p: [u64; N],
    /// $-p^{-1} \bmod 2^{64}$.
    pub ninv: u64,
    /// $R \bmod p$: the Montgomery form of 1.
    pub r1: [u64; N],
    /// $R^2 \bmod p$: converts into Montgomery form.
    pub r2: [u64; N],
}

/// $x + y$.
pub fn add<const N: usize>(m: &Modulus<N>, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    add_mod(a, b, &m.p)
}

/// $x - y$.
pub fn sub<const N: usize>(m: &Modulus<N>, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    sub_mod(a, b, &m.p)
}

/// $-x$.
pub fn neg<const N: usize>(m: &Modulus<N>, a: &[u64; N]) -> [u64; N] {
    sub_mod(&[0u64; N], a, &m.p)
}

/// $x \cdot y$.
pub fn mul<const N: usize>(m: &Modulus<N>, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    mont_mul(a, b, &m.p, m.ninv)
}

/// $x^2$.
pub fn sq<const N: usize>(m: &Modulus<N>, a: &[u64; N]) -> [u64; N] {
    mont_mul(a, a, &m.p, m.ninv)
}

/// $x = y$.
pub fn eq<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    eq_n(a, b)
}

/// $x = 0$.
pub fn is_zero<const N: usize>(a: &[u64; N]) -> bool {
    eq_n(a, &[0u64; N])
}

/// The element whose value is the plain integer `a` (limbs, $a < p$): $a \cdot R^2 \cdot R^{-1}$.
pub fn from_int<const N: usize>(m: &Modulus<N>, a: &[u64; N]) -> [u64; N] {
    mont_mul(a, &m.r2, &m.p, m.ninv)
}

/// The plain integer (limbs, below $p$) an element stands for: $x R \cdot 1 \cdot R^{-1}$.
pub fn to_int<const N: usize>(m: &Modulus<N>, a: &[u64; N]) -> [u64; N] {
    let mut one = [0u64; N];
    one[0] = 1;
    mont_mul(a, &one, &m.p, m.ninv)
}

/// The plain integer `a` (limbs) is below $p$.
pub fn is_canonical<const N: usize>(m: &Modulus<N>, a: &[u64; N]) -> bool {
    lt_n(a, &m.p)
}

/// $x^e$ for the integer $e$ (limbs), by square-and-multiply from the least significant bit, as
/// jam-lean's `powMod`. Runs over all $64N$ bits; bits above the top set bit only square the base.
pub fn pow<const N: usize>(m: &Modulus<N>, a: &[u64; N], e: &[u64; N]) -> [u64; N] {
    let mut r = m.r1;
    let mut b = *a;
    let mut i = 0;
    while i < N {
        let mut w = e[i];
        let mut k = 0;
        while k < 64 {
            if w % 2 == 1 {
                r = mont_mul(&r, &b, &m.p, m.ninv);
            }
            b = mont_mul(&b, &b, &m.p, m.ninv);
            w /= 2;
            k += 1;
        }
        i += 1;
    }
    r
}

/// The `N` limbs of the little-endian integer in octets `off .. off + 8N` of `bs`.
/// Requires `off + 8N <= bs.len()`.
pub fn limbs_from_le<const N: usize>(bs: &[u8], off: usize) -> [u64; N] {
    let mut r = [0u64; N];
    let mut i = 0;
    while i < N {
        let mut w = 0u64;
        let mut k = 0;
        while k < 8 {
            w = w * 256 + (bs[off + 8 * i + 7 - k] as u64);
            k += 1;
        }
        r[i] = w;
        i += 1;
    }
    r
}

/// The `N` limbs of the big-endian integer in octets `off .. off + 8N` of `bs`.
/// Requires `off + 8N <= bs.len()`.
pub fn limbs_from_be<const N: usize>(bs: &[u8], off: usize) -> [u64; N] {
    let mut r = [0u64; N];
    let mut i = 0;
    while i < N {
        let mut w = 0u64;
        let mut k = 0;
        while k < 8 {
            w = w * 256 + (bs[off + 8 * (N - 1 - i) + k] as u64);
            k += 1;
        }
        r[i] = w;
        i += 1;
    }
    r
}

/// Writes the integer `a` (limbs) little-endian into octets `off .. off + 8N` of `out`.
pub fn limbs_to_le<const N: usize>(a: &[u64; N], out: &mut [u8], off: usize) {
    let mut i = 0;
    while i < N {
        let mut w = a[i];
        let mut k = 0;
        while k < 8 {
            out[off + 8 * i + k] = (w % 256) as u8;
            w /= 256;
            k += 1;
        }
        i += 1;
    }
}

/// $x$ is a nonzero square (Euler's criterion: $x^{(p-1)/2} = 1$; jam-lean `Modular.isSquare`).
/// `half` is $(p - 1) / 2$.
pub fn is_square<const N: usize>(m: &Modulus<N>, a: &[u64; N], half: &[u64; N]) -> bool {
    eq_n(&pow(m, a, half), &m.r1)
}

/// $x^{2^k}$ by $k$ squarings.
pub fn sq_n<const N: usize>(m: &Modulus<N>, a: &[u64; N], k: u32) -> [u64; N] {
    let mut b = *a;
    let mut j = 0;
    while j < k {
        b = mont_mul(&b, &b, &m.p, m.ninv);
        j += 1;
    }
    b
}

/// The least $i < m$ with $u^{2^i} = 1$, or $m$ if there is none (the inner loop of jam-lean's
/// `sqrtTS`).
pub fn ts_order<const N: usize>(m: &Modulus<N>, u: &[u64; N], mm: u32) -> u32 {
    let mut i = 0;
    let mut u2 = *u;
    while i < mm {
        if eq_n(&u2, &m.r1) {
            return i;
        }
        u2 = mont_mul(&u2, &u2, &m.p, m.ninv);
        i += 1;
    }
    mm
}

/// Parameters of Tonelli–Shanks for $p - 1 = 2^s \cdot t$, $t$ odd.
pub struct TsParams<const N: usize> {
    pub s: u32,
    /// $t$.
    pub t: [u64; N],
    /// $(t + 1) / 2$.
    pub t1h: [u64; N],
    /// $(p - 1) / 2$.
    pub half: [u64; N],
    /// A quadratic non-residue $z$, as an element (Montgomery form).
    pub z: [u64; N],
}

/// A square root of $n$ by Tonelli–Shanks, step for step as jam-lean's `Modular.sqrtTS`; `None` if
/// $n$ is not a square.
pub fn sqrt_ts<const N: usize>(m: &Modulus<N>, ts: &TsParams<N>, n: &[u64; N]) -> Option<[u64; N]> {
    if is_zero(n) {
        return Some([0u64; N]);
    }
    if !is_square(m, n, &ts.half) {
        return None;
    }
    let mut mm = ts.s;
    let mut c = pow(m, &ts.z, &ts.t);
    let mut u = pow(m, n, &ts.t);
    let mut r = pow(m, n, &ts.t1h);
    let mut k = 0;
    while k < ts.s {
        if eq_n(&u, &m.r1) {
            break;
        }
        let i = ts_order(m, &u, mm);
        let e = if mm > i + 1 { mm - i - 1 } else { 0 };
        let b = sq_n(m, &c, e);
        mm = i;
        c = mont_mul(&b, &b, &m.p, m.ninv);
        u = mont_mul(&u, &c, &m.p, m.ninv);
        r = mont_mul(&r, &b, &m.p, m.ninv);
        k += 1;
    }
    if eq_n(&mont_mul(&r, &r, &m.p, m.ninv), n) {
        Some(r)
    } else {
        None
    }
}

/// $a^{-1}$ as jam-lean's `Field.invMod` computes it: the extended Euclidean algorithm on
/// $(p, a)$ with the same fuel ($2 \lfloor \log_2 p \rfloor + 4$ steps, each skipped once the
/// remainder is 0), returning the Bezout coefficient of $a$ mod $p$; 0 for 0. The remainders are
/// plain integers (`limbs::divmod_n`); the coefficients are kept mod $p$ as elements, which gives
/// the same result since the recurrence $s_2 = s_0 - q s_1$ is linear. Requires `m` to satisfy
/// `ModOk` ($2p \le 2^{64N}$).
pub fn inv_euclid<const N: usize>(m: &Modulus<N>, a: &[u64; N]) -> [u64; N] {
    let x = to_int(m, a);
    if limbs::is_zero_n(&x) {
        return [0u64; N];
    }
    let fuel = 2 * limbs::log2_n(&m.p) + 4;
    let mut r0 = m.p;
    let mut r1 = x;
    let mut s0 = [0u64; N];
    let mut s1 = m.r1;
    let mut k = 0;
    while k < fuel {
        if !limbs::is_zero_n(&r1) {
            let (q, r2) = limbs::divmod_n(&r0, &r1);
            // q <= r0 <= p: reduce once so that it is an element
            let qr = if limbs::lt_n(&q, &m.p) { q } else { limbs::sub_n(&q, &m.p).0 };
            let s2 = sub(m, &s0, &mul(m, &from_int(m, &qr), &s1));
            r0 = r1;
            r1 = r2;
            s0 = s1;
            s1 = s2;
        }
        k += 1;
    }
    s0
}
