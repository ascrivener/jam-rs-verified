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
    // an SRS too small for the domain
    let small = srs::Srs { g1: s.g1[..511].to_vec(), g2: s.g2.clone() };
    assert!(!v(&small, c, &c.sig));
}
