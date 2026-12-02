//! Ring VRF verification against the Draft 35 ring vectors (davxy/bandersnatch-vrf-spec 181aba2,
//! `bandersnatch_sha-512_ell2_ring.json`, ring size 255; and commit 0b7422f, domain 2048, ring size
//! 1791), with the mutations of jam-lean's `JamCryptoTest/ring/ring-d35.txt`, and each rejection
//! path alone.

mod common;
use common::{shake128, unhex, TestSha, TestShake};
use jam_ring::{srs, verify};

fn load_srs() -> srs::Srs {
    let bs = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin")).unwrap();
    srs::parse(&bs).expect("SRS parses")
}

struct Case { size: usize, root: Vec<u8>, ctx: Vec<u8>, msg: Vec<u8>, sig: Vec<u8>, valid: bool, out: Vec<u8> }

fn cases() -> Vec<Case> {
    include_str!("data/ring-proof-d35.txt")
        .lines()
        .filter(|l| l.starts_with("proof081 "))
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            let opt = |s: &str| if s == "-" { Vec::new() } else { unhex(s) };
            Case { size: f[1].parse().unwrap(), root: unhex(f[2]), ctx: opt(f[3]), msg: opt(f[4]), sig: unhex(f[5]), valid: f[6] == "1", out: opt(f[7]) }
        })
        .collect()
}

fn v(s: &srs::Srs, c: &Case, sig: &[u8]) -> bool {
    verify::verify081::<TestSha, TestShake>(s, c.size, &c.root, &c.ctx, &c.msg, sig)
}

#[test]
fn shake128_kat() {
    // FIPS 202 SHAKE128 of the empty string, and of 200 octets 0xa3 (NIST example values).
    assert_eq!(shake128(&[], 32), unhex("7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"));
    assert_eq!(&shake128(&[0xa3; 200], 512)[480..], &unhex("44c9fb359fd56ac0a9a75a743cff6862f17d7259ab075216c0699511643b6439")[..]);
}

#[test]
fn draft35_vectors() {
    let s = load_srs();
    let cs = cases();
    assert_eq!(cs.len(), 15);
    for (i, c) in cs.iter().enumerate() {
        assert_eq!(v(&s, c, &c.sig), c.valid, "vector {i}");
        if c.valid {
            assert_eq!(jam_bandersnatch::thin::output::<TestSha>(&c.sig).to_vec(), c.out, "output {i}");
        }
    }
    // JAM's rings: the domain 2048 vectors through `verify`.
    for c in cs.iter().filter(|c| c.size == 1791) {
        assert_eq!(verify::verify::<TestSha, TestShake>(&s, &c.root, &c.ctx, &c.msg, &c.sig), c.valid);
    }
}

/// The same domain 2048 vectors with jam-hash's proved instances (`Sha512Impl`, `Shake`) in place of
/// the test helpers.
#[test]
fn draft35_vectors_proved_hashes() {
    let s = load_srs();
    for c in cases().iter().filter(|c| c.size == 1791) {
        let ok = verify::verify::<jam_hash::Sha512Impl, jam_hash::Shake>(&s, &c.root, &c.ctx, &c.msg, &c.sig);
        assert_eq!(ok, c.valid);
    }
}

#[test]
fn rejections() {
    let s = load_srs();
    let c = &cases()[0];
    assert!(v(&s, c, &c.sig));
    // lengths
    assert!(!v(&s, c, &c.sig[..783]));
    assert!(!verify::verify081::<TestSha, TestShake>(&s, c.size, &c.root[..143], &c.ctx, &c.msg, &c.sig));
    // a root commitment that does not decompress (compression flag cleared)
    let mut r = c.root.clone();
    r[48] &= 0x7f;
    assert!(!verify::verify081::<TestSha, TestShake>(&s, c.size, &r, &c.ctx, &c.msg, &c.sig));
    // a ring-proof scalar at or above r (evaluation 0 set to all 0xff)
    let mut sig = c.sig.clone();
    for b in &mut sig[192 + 192..192 + 224] {
        *b = 0xff;
    }
    assert!(!v(&s, c, &sig));
    // other context: the Pedersen check fails
    let mut c2 = Case { ctx: c.ctx.clone(), ..Case { size: c.size, root: c.root.clone(), ctx: vec![], msg: c.msg.clone(), sig: vec![], valid: false, out: vec![] } };
    c2.ctx.push(0);
    assert!(!v(&s, &c2, &c.sig));
    // a point that is not on the curve, for the Bandersnatch fields
    let mut offc = [0u8; 32];
    let mut y = 2u8;
    loop {
        offc[0] = y;
        if jam_bandersnatch::codec::decode_on_curve(&offc).is_none() {
            break;
        }
        y += 1;
    }
    // the output point O does not decode
    let mut sig = c.sig.clone();
    sig[..32].copy_from_slice(&offc);
    assert!(!v(&s, c, &sig), "O decode");
    // the Pedersen proof does not decode (Ok off the curve; pk_com is checked again later, but
    // Pedersen decoding rejects it first)
    let mut sig = c.sig.clone();
    sig[96..128].copy_from_slice(&offc);
    assert!(!v(&s, c, &sig), "Pedersen decode");
    // a ring-proof G1 point does not decompress (compression flag cleared on c_bits)
    let mut sig = c.sig.clone();
    sig[192] &= 0x7f;
    assert!(!v(&s, c, &sig), "ring proof G1 decode");
    // only the KZG check fails: an evaluation changed (still below r), every decode and the
    // Pedersen proof unchanged
    let mut sig = c.sig.clone();
    sig[192 + 192] ^= 1;
    assert!(verify::decode_ring_proof(&sig[192..]).is_some());
    assert!(!v(&s, c, &sig), "KZG check");
    // the SRS's G2 points: fewer than two, or one that does not decode
    let one_g2 = srs::Srs { g1: s.g1.clone(), g2: s.g2[..1].to_vec() };
    assert!(!v(&one_g2, c, &c.sig), "one G2 point");
    let mut bad_g2 = srs::Srs { g1: s.g1.clone(), g2: s.g2.clone() };
    bad_g2.g2[0][100] ^= 1;
    assert!(jam_bls12381::pairing::g2_decode(&bad_g2.g2[0]).is_none());
    assert!(!v(&bad_g2, c, &c.sig), "G2 decode");
    // an SRS too small for the domain
    let small = srs::Srs { g1: s.g1[..511].to_vec(), g2: s.g2.clone() };
    assert!(!v(&small, c, &c.sig));
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): `verify` (JAM's domain 2048) rejects a
/// valid vector's signature with one octet changed, and a valid signature under another message.
#[test]
fn verify_rejects_through_the_jam_entry_point() {
    let s = load_srs();
    let c = cases().into_iter().find(|c| c.size == 1791 && c.valid).expect("a valid domain 2048 vector");
    assert!(verify::verify::<TestSha, TestShake>(&s, &c.root, &c.ctx, &c.msg, &c.sig));
    let mut bad = c.sig.clone();
    bad[40] ^= 1;
    assert!(!verify::verify::<TestSha, TestShake>(&s, &c.root, &c.ctx, &c.msg, &bad));
    let mut msg = c.msg.clone();
    msg.push(0);
    assert!(!verify::verify::<TestSha, TestShake>(&s, &c.root, &c.ctx, &msg, &c.sig));
}
