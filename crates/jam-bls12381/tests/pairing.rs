//! The pairing on the SRS: $e([\tau]G_1, G_2) = e(G_1, [\tau]G_2)$ (the KZG identity), a wrong
//! pairing rejected, non-degeneracy, and G2 decoding.

use jam_bls12381::g1::{self, Aff};
use jam_bls12381::pairing::{self, G2};
use jam_crypto_field::fq;

const SRS: &[u8] = include_bytes!("../data/bls12-381-srs-2-11-uncompressed-zcash.bin");

fn u64le(off: usize) -> usize {
    let mut v = 0usize;
    for i in 0..8 {
        v |= (SRS[off + i] as usize) << (8 * i);
    }
    v
}

fn g1_point(i: usize) -> Aff {
    g1::decode_uncompressed(SRS, 8 + 96 * i).unwrap()
}

fn g2_raw(i: usize) -> &'static [u8] {
    let off2 = 8 + 96 * u64le(0);
    assert_eq!(u64le(off2), 2);
    let o = off2 + 8 + 192 * i;
    &SRS[o..o + 192]
}

fn neg(p: &Aff) -> Aff {
    Aff { x: p.x, y: fq::neg(&p.y), inf: p.inf }
}

#[test]
fn kzg_identity() {
    let (g, tg) = (g1_point(0), g1_point(1));
    let h: G2 = pairing::g2_decode(g2_raw(0)).expect("G2 point 0");
    let th: G2 = pairing::g2_decode(g2_raw(1)).expect("G2 point 1");
    assert!(!h.inf && !th.inf);
    // e([τ]G1, G2) · e(-G1, [τ]G2) = 1
    assert!(pairing::pairing_check(&[(tg, h), (neg(&g), th)]), "bilinearity");
    // a wrong pairing: e([τ]G1, G2) · e(-[τ]G1, [τ]G2) ≠ 1
    assert!(!pairing::pairing_check(&[(tg, h), (neg(&tg), th)]), "wrong pairing rejected");
    // non-degenerate: e(G1, G2) ≠ 1, and e(P, Q) e(-P, Q) = 1
    assert!(!pairing::pairing_check(&[(g, h)]), "non-degenerate");
    assert!(pairing::pairing_check(&[(g, h), (neg(&g), h)]), "inverse");
    // the identity pairs to 1
    assert!(pairing::pairing_check(&[(g1::aff_inf(), h)]));
}

#[test]
fn g2_decode_rejections() {
    let raw = g2_raw(0).to_vec();
    assert!(pairing::g2_decode(&raw[..191]).is_none(), "length");
    let mut r = raw.clone();
    r[0] |= 0x80;
    assert!(pairing::g2_decode(&r).is_none(), "compression flag");
    let mut r = raw.clone();
    r[191] ^= 1;
    assert!(pairing::g2_decode(&r).is_none(), "off the twist");
    let mut inf = vec![0u8; 192];
    inf[0] = 0x40;
    assert!(pairing::g2_decode(&inf).unwrap().inf, "identity");
    inf[100] = 1;
    assert!(pairing::g2_decode(&inf).is_none(), "identity with a coordinate");
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): x.c0 + p (a non-canonical octet string
/// for the same field element) is rejected though the point it reduces to is on the twist. Of the
/// SRS's G2 coordinates only x.c0 leaves room below 2^381 for + p.
#[test]
fn g2_decode_rejects_non_canonical_x0() {
    let pbe = fq::to_be(&fq::neg(&fq::one())); // p - 1
    for i in 0..2 {
        let mut r = g2_raw(i).to_vec();
        // x.c0 (octets 48..96) += p, big-endian with carry: add (p - 1), then 1
        let mut carry = 1u16;
        for k in (0..48).rev() {
            let s = r[48 + k] as u16 + pbe[k] as u16 + carry;
            r[48 + k] = s as u8;
            carry = s >> 8;
        }
        assert_eq!(carry, 0);
        assert!(r[48] & 0xe0 == 0, "x.c0 + p has a flag bit");
        assert!(pairing::g2_decode(g2_raw(i)).is_some());
        assert!(pairing::g2_decode(&r).is_none(), "point {i}");
    }
}

/// The Miller loop with either point at infinity is 1.
#[test]
fn miller_with_an_infinite_point_is_one() {
    let q = pairing::g2_decode(g2_raw(0)).unwrap();
    let g2inf = pairing::G2 { x: q.x, y: q.y, inf: true };
    let p = g1_point(0);
    let g1inf = jam_bls12381::g1::Aff { x: p.x, y: p.y, inf: true };
    assert!(jam_bls12381::fq12::eq(&pairing::miller(&p, &g2inf), &jam_bls12381::fq12::one()));
    assert!(jam_bls12381::fq12::eq(&pairing::miller(&g1inf, &q), &jam_bls12381::fq12::one()));
    assert!(!jam_bls12381::fq12::eq(&pairing::miller(&p, &q), &jam_bls12381::fq12::one()));
}
