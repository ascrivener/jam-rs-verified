//! The tower's algebra: inverses, commutativity, distributivity, the defining relations
//! $u^2 = -1$, $v^3 = \xi$, $w^2 = v$, and `pow` against repeated multiplication.

use jam_bls12381::fq12::{self, Fq12};
use jam_bls12381::fq2::{self, Fq2};
use jam_bls12381::fq6::{self, Fq6};
use jam_crypto_field::fq;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^= z >> 31;
        z
    }
    fn fq(&mut self) -> fq::Fq {
        // a·2^128 + b·2^64 + c, from three words (spread over the field)
        let t = fq::from_u64(1 << 32);
        let t2 = fq::mul(&t, &t);
        let a = fq::from_u64(self.next());
        let b = fq::from_u64(self.next());
        fq::add(&fq::mul(&fq::mul(&a, &t2), &t2), &fq::add(&fq::mul(&b, &t2), &fq::from_u64(self.next())))
    }
    fn fq2(&mut self) -> Fq2 {
        Fq2 { a: self.fq(), b: self.fq() }
    }
    fn fq6(&mut self) -> Fq6 {
        Fq6 { c0: self.fq2(), c1: self.fq2(), c2: self.fq2() }
    }
    fn fq12(&mut self) -> Fq12 {
        Fq12 { d0: self.fq6(), d1: self.fq6() }
    }
}

#[test]
fn fq2_algebra() {
    let mut g = Lcg(1);
    let u = Fq2 { a: fq::zero(), b: fq::one() };
    assert!(fq2::eq(&fq2::mul(&u, &u), &fq2::neg(&fq2::one())), "u^2 = -1");
    for _ in 0..20 {
        let (x, y, z) = (g.fq2(), g.fq2(), g.fq2());
        assert!(fq2::eq(&fq2::mul(&x, &y), &fq2::mul(&y, &x)));
        assert!(fq2::eq(&fq2::mul(&x, &fq2::add(&y, &z)), &fq2::add(&fq2::mul(&x, &y), &fq2::mul(&x, &z))));
        assert!(fq2::eq(&fq2::sq(&x), &fq2::mul(&x, &x)));
        assert!(fq2::eq(&fq2::mul(&x, &fq2::inv(&x)), &fq2::one()), "x x^-1 = 1");
        let xi = Fq2 { a: fq::one(), b: fq::one() };
        assert!(fq2::eq(&fq2::mul_xi(&x), &fq2::mul(&x, &xi)));
        assert!(fq2::eq(&fq2::mul(&x, &fq2::conj(&x)), &Fq2 { a: fq::add(&fq::sq(&x.a), &fq::sq(&x.b)), b: fq::zero() }));
    }
    assert!(fq2::is_zero(&fq2::inv(&fq2::zero())));
}

#[test]
fn fq6_algebra() {
    let mut g = Lcg(2);
    let v = Fq6 { c0: fq2::zero(), c1: fq2::one(), c2: fq2::zero() };
    let v3 = fq6::mul(&fq6::mul(&v, &v), &v);
    let xi = Fq2 { a: fq::one(), b: fq::one() };
    assert!(fq6::eq(&v3, &Fq6 { c0: xi, c1: fq2::zero(), c2: fq2::zero() }), "v^3 = xi");
    for _ in 0..10 {
        let (x, y, z) = (g.fq6(), g.fq6(), g.fq6());
        assert!(fq6::eq(&fq6::mul(&x, &y), &fq6::mul(&y, &x)));
        assert!(fq6::eq(&fq6::mul(&fq6::mul(&x, &y), &z), &fq6::mul(&x, &fq6::mul(&y, &z))));
        assert!(fq6::eq(&fq6::mul_v(&x), &fq6::mul(&x, &v)));
        assert!(fq6::eq(&fq6::mul(&x, &fq6::inv(&x)), &fq6::one()), "x x^-1 = 1");
    }
}

#[test]
fn fq12_algebra() {
    let mut g = Lcg(3);
    let w = Fq12 { d0: fq6::zero(), d1: fq6::one() };
    let v = Fq6 { c0: fq2::zero(), c1: fq2::one(), c2: fq2::zero() };
    assert!(fq12::eq(&fq12::mul(&w, &w), &Fq12 { d0: v, d1: fq6::zero() }), "w^2 = v");
    for _ in 0..4 {
        let (x, y) = (g.fq12(), g.fq12());
        assert!(fq12::eq(&fq12::mul(&x, &y), &fq12::mul(&y, &x)));
        assert!(fq12::eq(&fq12::mul(&x, &fq12::inv(&x)), &fq12::one()), "x x^-1 = 1");
        // pow against repeated multiplication, and x^(a+b) = x^a x^b
        let mut p = fq12::one();
        for e in 0u64..6 {
            assert!(fq12::eq(&fq12::pow(&x, &[e]), &p), "x^{e}");
            p = fq12::mul(&p, &x);
        }
        let (a, b) = (g.next() >> 50, g.next() >> 50);
        let lhs = fq12::pow(&x, &[a + b]);
        let rhs = fq12::mul(&fq12::pow(&x, &[a]), &fq12::pow(&x, &[b]));
        assert!(fq12::eq(&lhs, &rhs), "x^(a+b)");
        assert!(fq12::eq(&fq12::pow(&x, &[0, 1]), &fq12::pow(&fq12::pow(&x, &[1 << 32]), &[1 << 32])), "two limbs");
    }
}
