//! $\mathbb{F}_{q^{12}} = \mathbb{F}_{q^6}[w]/(w^2 - v)$: $d_0 + d_1 w$ (jam-lean `Pairing.Fq12`).

use crate::fq2::{self, Fq2};
use crate::fq6::{self, Fq6};
use jam_crypto_field::fq::Fq;
use jam_crypto_field::limbs;

/// $d_0 + d_1 w$.
#[derive(Clone, Copy)]
pub struct Fq12 {
    pub d0: Fq6,
    pub d1: Fq6,
}

pub fn one() -> Fq12 {
    Fq12 { d0: fq6::one(), d1: fq6::zero() }
}

/// $x \in \mathbb{F}_{q^2}$ as an element of $\mathbb{F}_{q^{12}}$.
pub fn of_fq2(x: &Fq2) -> Fq12 {
    Fq12 { d0: Fq6 { c0: *x, c1: fq2::zero(), c2: fq2::zero() }, d1: fq6::zero() }
}

pub fn add(x: &Fq12, y: &Fq12) -> Fq12 {
    Fq12 { d0: fq6::add(&x.d0, &y.d0), d1: fq6::add(&x.d1, &y.d1) }
}

/// Karatsuba, as jam-lean's `Fq12.mul`.
pub fn mul(x: &Fq12, y: &Fq12) -> Fq12 {
    let t0 = fq6::mul(&x.d0, &y.d0);
    let t1 = fq6::mul(&x.d1, &y.d1);
    let m = fq6::mul(&fq6::add(&x.d0, &x.d1), &fq6::add(&y.d0, &y.d1));
    Fq12 { d0: fq6::add(&t0, &fq6::mul_v(&t1)), d1: fq6::sub(&m, &fq6::add(&t0, &t1)) }
}

/// $x^2$ (as jam-lean, the product $x \cdot x$).
pub fn sq(x: &Fq12) -> Fq12 {
    mul(x, x)
}

/// $x \cdot k$ for $k \in \mathbb{F}_q$.
pub fn scale(x: &Fq12, k: &Fq) -> Fq12 {
    Fq12 { d0: fq6::scale(&x.d0, k), d1: fq6::scale(&x.d1, k) }
}

/// $d_0 - d_1 w$.
pub fn conj(x: &Fq12) -> Fq12 {
    Fq12 { d0: x.d0, d1: fq6::neg(&x.d1) }
}

/// $x^{-1}$, as jam-lean's `Fq12.inv`.
pub fn inv(x: &Fq12) -> Fq12 {
    let d = fq6::sub(&fq6::mul(&x.d0, &x.d0), &fq6::mul_v(&fq6::mul(&x.d1, &x.d1)));
    let di = fq6::inv(&d);
    Fq12 { d0: fq6::mul(&x.d0, &di), d1: fq6::neg(&fq6::mul(&x.d1, &di)) }
}

/// $x^e$ by square-and-multiply from the top bit, as jam-lean's `Fq12.pow`: $n = \lfloor \log_2 e
/// \rfloor + 1$ rounds, each squaring and then multiplying by $x$ if bit $n - 1 - i$ of $e$ is set.
pub fn pow<const K: usize>(x: &Fq12, e: &[u64; K]) -> Fq12 {
    let n = limbs::log2_n(e) + 1;
    let mut acc = one();
    let mut i = 0;
    while i < n {
        acc = sq(&acc);
        if limbs::bit_n(e, n - 1 - i) == 1 {
            acc = mul(&acc, x);
        }
        i += 1;
    }
    acc
}

pub fn eq(x: &Fq12, y: &Fq12) -> bool {
    fq6::eq(&x.d0, &y.d0) && fq6::eq(&x.d1, &y.d1)
}
