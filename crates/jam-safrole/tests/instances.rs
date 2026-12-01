//! The proved instances through Safrole's traits: the Thin VRF vectors (Draft 35) through
//! `Vrf::bs_verify`/`bs_output`, and the ring proof and root vectors (domains 2048 and 512) through
//! `Ring::ring_verify`, `ring_output` and `ring_root`, with jam-hash's proved SHA-512 and SHAKE128 (`Sha512Impl`, `Shake`).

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
    // (ring size of the vectors, domain): the full chain's 2048 and the tiny/fuzz chains' 512
    for (ring_size, dom, n_proofs, n_roots) in [("1791", 2048usize, 2, 2), ("255", 512usize, 13, 7)] {
        let ring = Ring { srs: srs::parse(&bs).expect("SRS parses"), dom, h: Sha512Impl, k: Shake };
        let mut n = 0;
        let pre = format!("proof081 {ring_size} ");
        for l in include_str!("../../jam-ring/tests/data/ring-proof-d35.txt").lines().filter(|l| l.starts_with(&pre)) {
            let f: Vec<&str> = l.split_whitespace().collect();
            let (root, ctx, msg, proof) = (unhex(f[2]), opt(f[3]), opt(f[4]), unhex(f[5]));
            let valid = f[6] == "1";
            assert_eq!(ring.ring_verify(&root, &ctx, &msg, &proof), valid, "dom {dom}: {l}");
            if valid {
                assert_eq!(ring.ring_output(&proof).to_vec(), unhex(f[7]));
            }
            n += 1;
        }
        assert_eq!(n, n_proofs, "dom {dom}");
        let mut m = 0;
        let pre = format!("root081 {ring_size} ");
        for l in include_str!("../../jam-ring/tests/data/ring-root-d35.txt").lines().filter(|l| l.starts_with(&pre)) {
            let f: Vec<&str> = l.split_whitespace().collect();
            let keys: Vec<[u8; 32]> = f[3..].iter().map(|k| unhex(k).try_into().unwrap()).collect();
            assert_eq!(ring.ring_root(&keys), unhex(f[2]), "dom {dom}: {l}");
            m += 1;
        }
        assert_eq!(m, n_roots, "dom {dom}");
    }
}
