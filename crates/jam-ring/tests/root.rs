//! The ring root against the Draft 35 ring vectors (davxy/bandersnatch-vrf-spec 181aba2,
//! `bandersnatch_sha-512_ell2_ring.json`, rings of 8 keys, ring size 255), and the parts against
//! their definitions.

use jam_crypto_field::fr;
use jam_ring::{curve, ntt, root, srs};

fn hex(s: &str) -> Vec<u8> {
    let s = s.trim_start_matches("0x");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn load_srs() -> srs::Srs {
    let bs = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin")).unwrap();
    srs::parse(&bs).expect("SRS parses")
}

#[test]
fn srs_parses() {
    let s = load_srs();
    assert_eq!(s.g1.len(), 6145);
    assert_eq!(s.g2.len(), 2);
}

#[test]
fn srs_rejects_truncation() {
    let bs = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin")).unwrap();
    // too short for the count
    assert!(srs::parse(&bs[..7]).is_none());
    // the G1 count says more points than there are octets
    assert!(srs::parse(&bs[..8 + 96 * 10]).is_none());
    // G2 truncated: everything up to the G2 count, then one octet short of the points
    let n1 = srs::u64_le(&bs, 0) as usize;
    let off2 = 8 + 96 * n1;
    assert!(srs::parse(&bs[..off2 + 8 + 2 * 192 - 1]).is_none());
    // a G1 point off the curve: flip an octet of the first point's y
    let mut bad = bs.clone();
    bad[8 + 95] ^= 1;
    assert!(srs::parse(&bad).is_none());
}

#[test]
fn domain_sizes() {
    assert_eq!(root::keyset_size(2048), 1791);
    assert_eq!(root::domain_size(1791), 2048);
    assert_eq!(root::domain_size(255), 512);
    assert_eq!(root::next_pow2(1), 1);
    assert_eq!(root::next_pow2(5), 8);
}

#[test]
fn interpolate_inverts_evaluation() {
    // interpolating then evaluating at ω^i gives the values back
    let n = 8;
    let vals: Vec<fr::Fr> = (0..n).map(|i| fr::from_u64(3 * i as u64 + 1)).collect();
    let c = ntt::interpolate(&vals);
    let w = ntt::omega(n);
    for i in 0..n {
        let x = ntt::pow_u64(&w, i as u64);
        let mut acc = fr::zero();
        for j in (0..n).rev() {
            acc = fr::add(&fr::mul(&acc, &x), &c[j]);
        }
        assert!(fr::eq(&acc, &vals[i]));
    }
}

#[test]
fn constants_on_curve_and_in_subgroup() {
    for p in [curve::blinding_base(), curve::padding(), curve::accumulator_base()] {
        assert!(curve::on_curve(&p));
        assert!(curve::in_subgroup(&p));
    }
}

#[test]
fn decode_rejects() {
    // y ≥ r
    let mut bs = [0xffu8; 32];
    bs[31] = 0x7f;
    assert!(curve::decode_unchecked(&bs).is_none());
}

#[test]
fn ring_roots_d35() {
    let s = load_srs();
    let txt = include_str!("data/ring-root-d35.txt");
    let mut n = 0;
    for line in txt.lines().filter(|l| l.starts_with("root081 ")) {
        let f: Vec<&str> = line.split_whitespace().collect();
        let ring_size: usize = f[1].parse().unwrap();
        let want = hex(f[2]);
        let keys: Vec<[u8; 32]> = f[3..].iter().map(|k| hex(k).try_into().unwrap()).collect();
        let got = root::root_with(&s, ring_size, &keys, &curve::padding(), &curve::blinding_base());
        assert_eq!(got, want, "line {line}");
        n += 1;
    }
    assert_eq!(n, 9);
}

#[test]
fn root_empty_for_short_srs() {
    let s = srs::Srs { g1: Vec::new(), g2: Vec::new() };
    assert!(root::root(&s, &[]).is_empty());
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): the domain size at a power-of-two
/// boundary. n + 4 + 253 = 2048 (n = 1791, JAM's ring) fits the domain 2048; one more key needs 4096.
#[test]
fn domain_size_at_a_power_of_two() {
    use jam_ring::root::{domain_size, next_pow2};
    assert_eq!(domain_size(1791), 2048);
    assert_eq!(domain_size(1792), 4096);
    assert_eq!(next_pow2(2048), 2048);
    assert_eq!(next_pow2(2049), 4096);
    assert_eq!(next_pow2(1), 1);
    assert_eq!(next_pow2(3), 4);
}

/// Mutation triage: `root`, JAM's entry point (domain 2048, ring size 1791), on the vectors of that
/// size.
#[test]
fn jam_root_matches_vectors() {
    let s = load_srs();
    let txt = include_str!("data/ring-root-d35.txt");
    let mut n = 0;
    for line in txt.lines().filter(|l| l.starts_with("root081 1791 ")) {
        let f: Vec<&str> = line.split_whitespace().collect();
        let keys: Vec<[u8; 32]> = f[3..].iter().map(|k| hex(k).try_into().unwrap()).collect();
        assert_eq!(root::root(&s, &keys), hex(f[2]));
        n += 1;
    }
    assert!(n > 0);
}
