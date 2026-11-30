//! $\mathbb{F}_{q^6} = \mathbb{F}_{q^2}[v]/(v^3 - \xi)$: $c_0 + c_1 v + c_2 v^2$ (jam-lean `Pairing.Fq6`).

use crate::fq2::{self, Fq2};
use jam_crypto_field::fq::Fq;

/// $c_0 + c_1 v + c_2 v^2$.
#[derive(Clone, Copy)]
pub struct Fq6 {
    pub c0: Fq2,
    pub c1: Fq2,
    pub c2: Fq2,
}

pub fn zero() -> Fq6 {
    Fq6 { c0: fq2::zero(), c1: fq2::zero(), c2: fq2::zero() }
}

pub fn one() -> Fq6 {
    Fq6 { c0: fq2::one(), c1: fq2::zero(), c2: fq2::zero() }
}

pub fn add(x: &Fq6, y: &Fq6) -> Fq6 {
    Fq6 { c0: fq2::add(&x.c0, &y.c0), c1: fq2::add(&x.c1, &y.c1), c2: fq2::add(&x.c2, &y.c2) }
}

pub fn sub(x: &Fq6, y: &Fq6) -> Fq6 {
    Fq6 { c0: fq2::sub(&x.c0, &y.c0), c1: fq2::sub(&x.c1, &y.c1), c2: fq2::sub(&x.c2, &y.c2) }
}

pub fn neg(x: &Fq6) -> Fq6 {
    Fq6 { c0: fq2::neg(&x.c0), c1: fq2::neg(&x.c1), c2: fq2::neg(&x.c2) }
}

/// Karatsuba, as jam-lean's `Fq6.mul`.
pub fn mul(x: &Fq6, y: &Fq6) -> Fq6 {
    let t0 = fq2::mul(&x.c0, &y.c0);
    let t1 = fq2::mul(&x.c1, &y.c1);
    let t2 = fq2::mul(&x.c2, &y.c2);
    let m12 = fq2::mul(&fq2::add(&x.c1, &x.c2), &fq2::add(&y.c1, &y.c2));
    let c0 = fq2::add(&t0, &fq2::mul_xi(&fq2::sub(&m12, &fq2::add(&t1, &t2))));
    let m01 = fq2::mul(&fq2::add(&x.c0, &x.c1), &fq2::add(&y.c0, &y.c1));
    let c1 = fq2::add(&fq2::sub(&m01, &fq2::add(&t0, &t1)), &fq2::mul_xi(&t2));
    let m02 = fq2::mul(&fq2::add(&x.c0, &x.c2), &fq2::add(&y.c0, &y.c2));
    let c2 = fq2::add(&fq2::sub(&m02, &fq2::add(&t0, &t2)), &t1);
    Fq6 { c0, c1, c2 }
}

/// $x \cdot v$: $(\xi c_2, c_0, c_1)$.
pub fn mul_v(x: &Fq6) -> Fq6 {
    Fq6 { c0: fq2::mul_xi(&x.c2), c1: x.c0, c2: x.c1 }
}

/// $x \cdot k$ for $k \in \mathbb{F}_q$.
pub fn scale(x: &Fq6, k: &Fq) -> Fq6 {
    Fq6 { c0: fq2::scale(&x.c0, k), c1: fq2::scale(&x.c1, k), c2: fq2::scale(&x.c2, k) }
}

/// $x^{-1}$, as jam-lean's `Fq6.inv`.
pub fn inv(x: &Fq6) -> Fq6 {
    let t0 = fq2::sub(&fq2::sq(&x.c0), &fq2::mul_xi(&fq2::mul(&x.c1, &x.c2)));
    let t1 = fq2::sub(&fq2::mul_xi(&fq2::sq(&x.c2)), &fq2::mul(&x.c0, &x.c1));
    let t2 = fq2::sub(&fq2::sq(&x.c1), &fq2::mul(&x.c0, &x.c2));
    let d = fq2::add(
        &fq2::mul(&x.c0, &t0),
        &fq2::mul_xi(&fq2::add(&fq2::mul(&x.c2, &t1), &fq2::mul(&x.c1, &t2))),
    );
    let di = fq2::inv(&d);
    Fq6 { c0: fq2::mul(&t0, &di), c1: fq2::mul(&t1, &di), c2: fq2::mul(&t2, &di) }
}

pub fn eq(x: &Fq6, y: &Fq6) -> bool {
    fq2::eq(&x.c0, &y.c0) && fq2::eq(&x.c1, &y.c1) && fq2::eq(&x.c2, &y.c2)
}
