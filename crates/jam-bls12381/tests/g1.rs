//! G1 on the SRS points: decoding, encodings round trip, subgroup membership, and the group law
//! (doubling against addition, mixed against Jacobian addition, scalar multiplication).

use jam_bls12381::g1::{self, Aff, Jac};
use jam_crypto_field::fq;

const SRS: &[u8] = include_bytes!("../data/bls12-381-srs-2-11-uncompressed-zcash.bin");

fn point(i: usize) -> Aff {
    g1::decode_uncompressed(SRS, 8 + 96 * i).expect("SRS point")
}

fn same(p: &Jac, q: &Jac) -> bool {
    let (a, b) = (g1::to_aff(p), g1::to_aff(q));
    a.inf == b.inf && fq::eq(&a.x, &b.x) && fq::eq(&a.y, &b.y)
}

#[test]
fn srs_points_decode_and_round_trip() {
    for i in 0..8 {
        let p = point(i);
        assert!(!p.inf && g1::on_curve(&p) && g1::in_subgroup(&p), "point {i}");
        assert_eq!(g1::encode_uncompressed(&p).to_vec(), SRS[8 + 96 * i..8 + 96 * (i + 1)].to_vec());
        let c = g1::compress(&p);
        let q = g1::decompress(&c).expect("decompress");
        assert!(fq::eq(&p.x, &q.x) && fq::eq(&p.y, &q.y) && !q.inf, "round trip {i}");
    }
    let inf = g1::aff_inf();
    assert!(g1::decompress(&g1::compress(&inf)).unwrap().inf);
    assert!(g1::decode_uncompressed(&g1::encode_uncompressed(&inf), 0).unwrap().inf);
}

#[test]
fn group_law() {
    let (p, q) = (point(0), point(1));
    let (pj, qj) = (g1::aff_to_jac(&p), g1::aff_to_jac(&q));
    assert!(same(&g1::dbl(&pj), &g1::add_j(&pj, &pj)), "dbl = add");
    assert!(same(&g1::add_mixed(&pj, &q), &g1::add_j(&pj, &qj)), "mixed = Jacobian");
    assert!(same(&g1::add_j(&pj, &qj), &g1::add_j(&qj, &pj)), "commutative");
    assert!(same(&g1::add_j(&pj, &g1::neg_j(&pj)), &g1::jac_zero()), "p - p = 0");
    // [a + b]p = [a]p + [b]p, [3]p = p + p + p
    let (a, b) = (0x1234_5678_9abc_def0u64, 0x0fed_cba9_8765_4321u64);
    let lhs = g1::smul(&pj, &[a + b]);
    let rhs = g1::add_j(&g1::smul(&pj, &[a]), &g1::smul(&pj, &[b]));
    assert!(same(&lhs, &rhs), "smul additive");
    assert!(same(&g1::smul(&pj, &[3]), &g1::add_j(&g1::dbl(&pj), &pj)), "[3]p");
    assert!(same(&g1::smul(&pj, &[0]), &g1::jac_zero()), "[0]p");
}

#[test]
fn rejections() {
    let enc = g1::encode_uncompressed(&point(0));
    // the compressed flag set on an uncompressed encoding
    let mut e = enc;
    e[0] |= 0x80;
    assert!(g1::decode_uncompressed(&e, 0).is_none(), "compression flag");
    // y changed: off the curve
    let mut e = enc;
    e[95] ^= 1;
    assert!(g1::decode_uncompressed(&e, 0).is_none(), "off curve");
    // truncated input
    assert!(g1::decode_uncompressed(&enc[..95], 0).is_none(), "truncated");
    // compressed: missing flag, wrong length, infinity with x != 0, x not on the curve
    let c = g1::compress(&point(0));
    let mut d = c;
    d[0] &= 0x7f;
    assert!(g1::decompress(&d).is_none(), "missing compression flag");
    assert!(g1::decompress(&c[..47]).is_none(), "length");
    let mut d = c;
    d[0] |= 0x40;
    assert!(g1::decompress(&d).is_none(), "infinity flag with x");
    let mut found = false;
    let mut d = c;
    for t in 0..64u8 {
        d[47] = c[47] ^ t;
        if t != 0 && g1::decompress(&d).is_none() {
            found = true;
            break;
        }
    }
    assert!(found, "some x is not on the curve");
}

/// Pippenger against the naive sum of scalar multiples, for several sizes (several windows).
#[test]
fn msm_matches_naive() {
    let mut seed = 0x1234_5678u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed ^ (seed >> 29)
    };
    for &n in &[1usize, 3, 8, 40] {
        let pts: Vec<Aff> = (0..n).map(point).collect();
        let ks: Vec<[u64; 4]> = (0..n).map(|_| [next(), next(), next(), next() >> 2]).collect();
        let mut naive = g1::jac_zero();
        for i in 0..n {
            naive = g1::add_j(&naive, &g1::smul(&g1::aff_to_jac(&pts[i]), &ks[i]));
        }
        assert!(same(&g1::msm(&pts, &ks), &naive), "n = {n}");
    }
    // extra scalars are ignored; zero scalars contribute nothing
    let pts: Vec<Aff> = (0..2).map(point).collect();
    assert!(same(&g1::msm(&pts, &[[0; 4], [0; 4], [5, 0, 0, 0]]), &g1::jac_zero()));
    assert!(g1::window(1) >= 1 && g1::window(2048) <= 16);
}
