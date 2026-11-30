//! $\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2 + 1)$: $a + b u$ (jam-lean `Pairing.Fq2`).

use jam_crypto_field::fq::{self, Fq};

/// $a + b u$.
#[derive(Clone, Copy)]
pub struct Fq2 {
    pub a: Fq,
    pub b: Fq,
}

/// 0.
pub fn zero() -> Fq2 {
    Fq2 { a: fq::zero(), b: fq::zero() }
}

/// 1.
pub fn one() -> Fq2 {
    Fq2 { a: fq::one(), b: fq::zero() }
}

pub fn add(x: &Fq2, y: &Fq2) -> Fq2 {
    Fq2 { a: fq::add(&x.a, &y.a), b: fq::add(&x.b, &y.b) }
}

pub fn sub(x: &Fq2, y: &Fq2) -> Fq2 {
    Fq2 { a: fq::sub(&x.a, &y.a), b: fq::sub(&x.b, &y.b) }
}

pub fn neg(x: &Fq2) -> Fq2 {
    Fq2 { a: fq::neg(&x.a), b: fq::neg(&x.b) }
}

/// Karatsuba: $t_0 = a a'$, $t_1 = b b'$, $(t_0 - t_1) + ((a + b)(a' + b') - t_0 - t_1) u$.
pub fn mul(x: &Fq2, y: &Fq2) -> Fq2 {
    let t0 = fq::mul(&x.a, &y.a);
    let t1 = fq::mul(&x.b, &y.b);
    let s = fq::mul(&fq::add(&x.a, &x.b), &fq::add(&y.a, &y.b));
    Fq2 { a: fq::sub(&t0, &t1), b: fq::sub(&fq::sub(&s, &t0), &t1) }
}

/// $(a + b)(a - b) + 2ab\,u$.
pub fn sq(x: &Fq2) -> Fq2 {
    Fq2 {
        a: fq::mul(&fq::add(&x.a, &x.b), &fq::sub(&x.a, &x.b)),
        b: fq::mul(&fq::add(&x.a, &x.a), &x.b),
    }
}

/// $x \cdot k$ for $k \in \mathbb{F}_q$.
pub fn scale(x: &Fq2, k: &Fq) -> Fq2 {
    Fq2 { a: fq::mul(&x.a, k), b: fq::mul(&x.b, k) }
}

/// $x \cdot \xi$, $\xi = 1 + u$: $(a - b) + (a + b) u$.
pub fn mul_xi(x: &Fq2) -> Fq2 {
    Fq2 { a: fq::sub(&x.a, &x.b), b: fq::add(&x.a, &x.b) }
}

/// $x^{-1} = (a - b u) / (a^2 + b^2)$; 0 for 0.
pub fn inv(x: &Fq2) -> Fq2 {
    let d = fq::inv_euclid(&fq::add(&fq::sq(&x.a), &fq::sq(&x.b)));
    Fq2 { a: fq::mul(&x.a, &d), b: fq::neg(&fq::mul(&x.b, &d)) }
}

pub fn is_zero(x: &Fq2) -> bool {
    fq::is_zero(&x.a) && fq::is_zero(&x.b)
}

/// The Frobenius $x \mapsto x^q$: $a - b u$.
pub fn conj(x: &Fq2) -> Fq2 {
    Fq2 { a: x.a, b: fq::neg(&x.b) }
}

pub fn eq(x: &Fq2, y: &Fq2) -> bool {
    fq::eq(&x.a, &y.a) && fq::eq(&x.b, &y.b)
}

/// $x^e$ by square-and-multiply from the top bit, as jam-lean's `Fq2.pow`.
pub fn pow<const K: usize>(x: &Fq2, e: &[u64; K]) -> Fq2 {
    let n = jam_crypto_field::limbs::log2_n(e) + 1;
    let mut acc = one();
    let mut i = 0;
    while i < n {
        acc = sq(&acc);
        if jam_crypto_field::limbs::bit_n(e, n - 1 - i) == 1 {
            acc = mul(&acc, x);
        }
        i += 1;
    }
    acc
}
