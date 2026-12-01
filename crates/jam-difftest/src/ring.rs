//! Differential cases for `jam_ring` (the ring root). Each line is checked by
//! `lean/DiffTest/JamRing.lean` (the generated Lean) and by the compiled oracle (`oracle/`,
//! jam-lean's `Ring.Srs.parse` and `Ring.root`):
//!
//! * `ring_root <srs> <ring_size> <keys> <root>`: parse the SRS octets, then the ring root of the
//!   keys (32 octets each, concatenated; `-` if none) for rings of up to `ring_size` keys, with the
//!   GP v0.8.1 constants (`Reading.vectors`); `<root>` is `-` if the SRS does not parse.
//! * `ring_decode <key> <xy>`: key decoding (`Curve.decode`), the point's coordinates as 32 octets
//!   each, little endian, concatenated (`-` if none).
//! * `ring_interp <evals> <coeffs>`: interpolation over $\langle\omega\rangle$ (`Ring.interpolate`),
//!   elements as 32 octets each, little endian, concatenated.
//! * `ring_verify <srs> <ring_size> <root> <ctx> <msg> <proof> <0|1>`: ring VRF verification
//!   (`Ring.verify081 … .vectors`) with the SRS octets parsed; SHA-512 and SHAKE128 are the crate
//!   tests' (FIPS 180-4, FIPS 202) here and jam-lean's in the Lean (`Bridge.sha512Inst`,
//!   `Bridge.shake128Inst`). By default two cheap rejections with a one-point SRS (a short proof, a
//!   root that does not decompress); `DIFFTEST_SCALE=full` adds the first Draft 35 proof vector
//!   (SRS cut to 512 points; slow interpreted); the oracle checks all 15 proof lines, each with 7
//!   one-bit changes.
//!
//! The components run at every scale (they are cheap): the Draft 35 keys, the same with one octet
//! changed, the all-0xff key ($y \ge r$), and interpolation of 8 pseudo-random values.
//!
//! The SRS is the shipped one cut to the G1 points the domain needs: 512 for ring size 255 (a line
//! of about 100 kB), 2048 for ring size 1791 (GP v0.8.1's domain, about 400 kB). Cases: the Draft
//! 35 ring vectors, the same keys reordered, with one key changed (it then does not decode and
//! stands for the padding point), no keys, and an SRS with a changed G1 point (it does not parse).
//! The generated Lean runs interpreted, very slowly for a whole root (over half an hour for one
//! domain-512 root, three 512-point MSMs), so by default no `ring_root` case runs there;
//! `DIFFTEST_SCALE=full` (the nightly) runs the first vector, and `DIFFTEST_SCALE=oracle` (the
//! compiled oracle, seconds) runs them all, including the ring-size-1791 ones.

use std::io::{self, Write};

use crate::{full_scale, hex, Lcg};
use jam_crypto_field::fr;
use jam_ring::{curve, ntt, root, srs, verify};

#[allow(dead_code)]
#[path = "../../jam-ring/tests/common/mod.rs"]
mod hashes;
use hashes::{TestSha, TestShake};

const SRS: &[u8] = include_bytes!("../../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin");
const VECTORS: &str = include_str!("../../jam-ring/tests/data/ring-root-d35.txt");
const PROOFS: &str = include_str!("../../jam-ring/tests/data/ring-proof-d35.txt");

fn hx(b: &[u8]) -> String {
    if b.is_empty() { "-".to_string() } else { hex(b) }
}

fn verify_case(w: &mut impl Write, srs_bytes: &[u8], ring_size: usize, rt: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> io::Result<()> {
    let b = match srs::parse(srs_bytes) {
        None => false,
        Some(s) => verify::verify081::<TestSha, TestShake>(&s, ring_size, rt, ctx, msg, proof),
    };
    writeln!(w, "ring_verify {} {} {} {} {} {} {}", hex(srs_bytes), ring_size, hx(rt), hx(ctx), hx(msg), hx(proof), b as u8)
}

fn unhex(s: &str) -> Vec<u8> {
    let s = s.trim_start_matches("0x");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The shipped SRS with only its first `n` G1 points (the G1 count rewritten), and both G2 points.
fn small_srs(n: usize) -> Vec<u8> {
    let n1 = srs::u64_le(SRS, 0) as usize;
    let off2 = 8 + 96 * n1;
    let mut out = Vec::new();
    out.extend_from_slice(&(n as u64).to_le_bytes());
    out.extend_from_slice(&SRS[8..8 + 96 * n]);
    out.extend_from_slice(&SRS[off2..]);
    out
}

fn case(w: &mut impl Write, srs_bytes: &[u8], ring_size: usize, keys: &[[u8; 32]]) -> io::Result<()> {
    let kh = if keys.is_empty() { "-".to_string() } else { keys.iter().map(|k| hex(k)).collect::<String>() };
    let out = match srs::parse(srs_bytes) {
        None => "-".to_string(),
        Some(s) => {
            let r = root::root_with(&s, ring_size, keys, &curve::padding(), &curve::blinding_base());
            if r.is_empty() { "-".to_string() } else { hex(&r) }
        }
    };
    writeln!(w, "ring_root {} {} {} {}", hex(srs_bytes), ring_size, kh, out)
}

fn decode_case(w: &mut impl Write, key: &[u8; 32]) -> io::Result<()> {
    match curve::decode(key) {
        None => writeln!(w, "ring_decode {} -", hex(key)),
        Some(p) => writeln!(w, "ring_decode {} {}{}", hex(key), hex(&fr::to_le(&p.x)), hex(&fr::to_le(&p.y))),
    }
}

fn interp_case(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let vals: Vec<fr::Fr> = (0..n).map(|_| fr::from_u64(rng.next())).collect();
    let c = ntt::interpolate(&vals);
    let enc = |v: &[fr::Fr]| v.iter().map(|x| hex(&fr::to_le(x))).collect::<String>();
    writeln!(w, "ring_interp {} {}", enc(&vals), enc(&c))
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let oracle = std::env::var("DIFFTEST_SCALE").map_or(false, |v| v == "oracle");
    let full = full_scale() || oracle;
    let s = small_srs(512);
    let s2048 = small_srs(2048);
    let vs: Vec<(usize, Vec<[u8; 32]>)> = VECTORS
        .lines()
        .filter(|l| l.starts_with("root081 "))
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            (f[1].parse().unwrap(), f[3..].iter().map(|k| unhex(k).try_into().unwrap()).collect())
        })
        .collect();
    for (idx, k) in vs[0].1.iter().enumerate() {
        decode_case(w, k)?;
        let mut b = *k;
        b[idx % 32] ^= 1;
        decode_case(w, &b)?;
    }
    let mut big = [0xffu8; 32];
    big[31] = 0x7f;
    decode_case(w, &big)?;
    interp_case(w, rng, 8)?;
    interp_case(w, rng, 4)?;
    let pv: Vec<(usize, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>)> = PROOFS
        .lines()
        .filter(|l| l.starts_with("proof081 "))
        .map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            let opt = |x: &str| if x == "-" { Vec::new() } else { unhex(x) };
            (f[1].parse().unwrap(), unhex(f[2]), opt(f[3]), opt(f[4]), unhex(f[5]))
        })
        .collect();
    {
        // Rejected before the SRS is read, so a one-point SRS (cheap to parse interpreted) suffices.
        let s1 = small_srs(1);
        let (rs, rt, ctx, msg, proof) = &pv[0];
        verify_case(w, &s1, *rs, rt, ctx, msg, &proof[..783])?;
        let mut bad = rt.clone();
        bad[0] &= 0x7f;
        verify_case(w, &s1, *rs, &bad, ctx, msg, proof)?;
    }
    if full {
        for (idx, (rs, rt, ctx, msg, proof)) in pv.iter().enumerate() {
            if !oracle && idx > 0 {
                break;
            }
            let srs_bytes = if *rs == 255 { &s } else if oracle { &s2048 } else { continue };
            verify_case(w, srs_bytes, *rs, rt, ctx, msg, proof)?;
            if oracle {
                for k in [0usize, 40, 100, 200, 300, 500, 700] {
                    let mut p2 = proof.clone();
                    p2[k] ^= 1;
                    verify_case(w, srs_bytes, *rs, rt, ctx, msg, &p2)?;
                }
            }
        }
    }
    if !full {
        return Ok(());
    }
    for (idx, (rs, keys)) in vs.iter().enumerate() {
        if !oracle && idx > 0 {
            break;
        }
        let srs_bytes = match *rs {
            255 => &s,
            _ if oracle => &s2048,
            _ => continue,
        };
        case(w, srs_bytes, *rs, keys)?;
        if oracle {
            let mut rev = keys.clone();
            rev.reverse();
            case(w, srs_bytes, *rs, &rev)?;
            let mut bad = keys.clone();
            let j = idx % bad.len();
            bad[j][0] ^= 1;
            case(w, srs_bytes, *rs, &bad)?;
        }
    }
    if oracle {
        case(w, &s, 255, &[])?;
        let mut broken = s.clone();
        broken[8 + 95] ^= 1;
        case(w, &broken, 255, &vs[0].1)?;
    }
    Ok(())
}
