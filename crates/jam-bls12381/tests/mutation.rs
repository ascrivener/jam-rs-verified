//! Cases added by the mutation triage (docs/audits/2026-12-mutation-triage.md): the tower's
//! equality and zero tests on elements that differ in one component only, and a curve point outside
//! the prime-order subgroup, which `in_subgroup` and `decompress` must reject.

use jam_bls12381::fq12::{self, Fq12};
use jam_bls12381::fq2::{self, Fq2};
use jam_bls12381::fq6::{self, Fq6};
use jam_bls12381::g1::{self, Aff};
use jam_crypto_field::fq;

fn f2(a: u64, b: u64) -> Fq2 {
    Fq2 { a: fq::from_u64(a), b: fq::from_u64(b) }
}

fn f6(c0: Fq2, c1: Fq2, c2: Fq2) -> Fq6 {
    Fq6 { c0, c1, c2 }
}

#[test]
fn fq2_zero_and_eq_look_at_both_components() {
    assert!(fq2::is_zero(&f2(0, 0)));
    assert!(!fq2::is_zero(&f2(0, 1)));
    assert!(!fq2::is_zero(&f2(1, 0)));
    assert!(fq2::eq(&f2(3, 4), &f2(3, 4)));
    assert!(!fq2::eq(&f2(3, 4), &f2(3, 5)));
    assert!(!fq2::eq(&f2(3, 4), &f2(2, 4)));
}

#[test]
fn fq6_fq12_eq_look_at_every_component() {
    let x = f6(f2(1, 2), f2(3, 4), f2(5, 6));
    assert!(fq6::eq(&x, &x));
    assert!(!fq6::eq(&x, &f6(f2(0, 2), f2(3, 4), f2(5, 6))));
    assert!(!fq6::eq(&x, &f6(f2(1, 2), f2(0, 4), f2(5, 6))));
    assert!(!fq6::eq(&x, &f6(f2(1, 2), f2(3, 4), f2(0, 6))));
    let y = f6(f2(7, 8), f2(9, 10), f2(11, 12));
    let w = Fq12 { d0: x, d1: y };
    assert!(fq12::eq(&w, &w));
    assert!(!fq12::eq(&w, &Fq12 { d0: y, d1: y }));
    assert!(!fq12::eq(&w, &Fq12 { d0: x, d1: x }));
}

/// The first point $(x, y)$ on $y^2 = x^3 + 4$ with $x = 1, 2, \ldots$ (and the smaller root).
fn first_curve_point() -> Aff {
    for x in 1u64.. {
        let xe = fq::from_u64(x);
        let y2 = fq::add(&fq::mul(&fq::sq(&xe), &xe), &fq::from_u64(4));
        let y = fq::sqrt_candidate(&y2);
        if fq::eq(&fq::sq(&y), &y2) {
            let y = if fq::gt_half(&y) { fq::neg(&y) } else { y };
            return Aff { x: xe, y, inf: false };
        }
    }
    unreachable!()
}

#[test]
fn point_outside_the_subgroup_is_rejected() {
    let p = first_curve_point();
    assert!(g1::on_curve(&p));
    // The cofactor is not 1, so a small-x point is (overwhelmingly) outside the subgroup.
    assert!(!g1::in_subgroup(&p));
    assert!(g1::decompress(&g1::compress(&p)).is_none());
    // The uncompressed decoding checks the curve only, so it accepts the point.
    let q = g1::decode_uncompressed(&g1::encode_uncompressed(&p), 0).expect("on the curve");
    assert!(fq::eq(&q.x, &p.x) && fq::eq(&q.y, &p.y));
}

#[test]
fn non_canonical_coordinates_are_rejected() {
    // x = P (the field order), y = 0: the coordinate is out of range, whatever the curve says.
    let mut p_be = fq::to_be(&fq::neg(&fq::one())); // P - 1
    p_be[47] += 1; // P (P - 1 ends in 0xaa)
    let mut c = p_be;
    c[0] |= 0x80;
    assert!(g1::decompress(&c).is_none());
    let mut u = [0u8; 96];
    u[..48].copy_from_slice(&p_be);
    assert!(g1::decode_uncompressed(&u, 0).is_none());
}
