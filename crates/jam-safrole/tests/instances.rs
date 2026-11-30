//! The proved instances through Safrole's traits: the Thin VRF vectors (Draft 35) through
//! `Vrf::bs_verify`/`bs_output`, and the domain-2048 ring proof vectors through `Ring::ring_verify`
//! and `ring_output`, with jam-hash's proved SHA-512 and SHAKE128 (`Sha512Impl`, `Shake`).

#[allow(dead_code)]
#[path = "../../jam-ring/tests/common/mod.rs"]
mod common;
use common::unhex;
use jam_hash::{Sha512Impl, Shake};
use jam_ring::srs;
use jam_safrole::instances::{Ring, Vrf};
use jam_safrole::{BsRing, BsVrf};

fn opt(x: &str) -> Vec<u8> {
    if x == "-" { Vec::new() } else { unhex(x) }
}

#[test]
fn thin_through_bs_vrf() {
    let v: Vec<Vec<String>> = include_str!("../../jam-bandersnatch/tests/vectors/bandersnatch_thin.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| l.split_whitespace().map(String::from).collect())
        .collect();
    assert_eq!(v.len(), 7);
    for f in &v {
        let mut sig = unhex(&f[6]);
        sig.extend(unhex(&f[8]));
        sig.extend(unhex(&f[9]));
        assert!(<Vrf<Sha512Impl> as BsVrf>::bs_verify(&unhex(&f[2]), &unhex(&f[3]), &unhex(&f[4]), &sig), "{}", f[0]);
        assert_eq!(<Vrf<Sha512Impl> as BsVrf>::bs_output(&sig).to_vec(), unhex(&f[7]));
        sig[0] ^= 1;
        assert!(!<Vrf<Sha512Impl> as BsVrf>::bs_verify(&unhex(&f[2]), &unhex(&f[3]), &unhex(&f[4]), &sig));
    }
}

#[test]
fn ring_through_bs_ring() {
    let bs = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin")).unwrap();
    let ring = Ring { srs: srs::parse(&bs).expect("SRS parses"), h: Sha512Impl, k: Shake };
    let mut n = 0;
    for l in include_str!("../../jam-ring/tests/data/ring-proof-d35.txt").lines().filter(|l| l.starts_with("proof081 1791 ")) {
        let f: Vec<&str> = l.split_whitespace().collect();
        let (root, ctx, msg, proof) = (unhex(f[2]), opt(f[3]), opt(f[4]), unhex(f[5]));
        let valid = f[6] == "1";
        assert_eq!(ring.ring_verify(&root, &ctx, &msg, &proof), valid);
        if valid {
            assert_eq!(ring.ring_output(&proof).to_vec(), unhex(f[7]));
        }
        n += 1;
    }
    assert_eq!(n, 2);
    // the root of no keys over the domain 2048 is 144 octets
    assert_eq!(ring.ring_root(&[]).len(), 144);
}
