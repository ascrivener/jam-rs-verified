//! Differential tests of the Rust crates against the executable Lean that Aeneas generates from
//! them (`lean/DiffTest.lean`).
//!
//! This binary runs the Rust functions on boundary and pseudo-random inputs and writes one line per
//! case: the function, its inputs and the Rust output, octets in hex (`-` for none). The Lean side
//! runs the generated function on the same inputs and fails on any difference. The proofs relate
//! the generated Lean to jam-lean; these tests check, empirically, that the generated Lean behaves
//! like the compiled Rust, i.e. they exercise the trusted base (rustc, Charon, Aeneas and its
//! standard-library models).
//!
//! Usage: `cargo run -p jam-difftest -- [N]` (N random cases per function, default 20000).

use std::fmt::Write as _;
use std::io::{self, BufWriter, Write};

/// A fixed-seed 64-bit LCG (Knuth's MMIX constants), so the cases are reproducible.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    /// A value whose bit length is spread over 0..=64, so small and large values both occur.
    fn spread(&mut self) -> u64 {
        let x = self.next();
        match self.next() % 65 {
            64 => 0,
            s => x >> s,
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    let mut s = String::with_capacity(2 * bytes.len());
    for b in bytes {
        write!(s, "{b:02x}").unwrap();
    }
    s
}

/// `encode_fixed <l> <x> <prefix> <output>`: `output` is `prefix` after `encode_fixed(l, x, _)`.
fn encode_fixed_case(w: &mut impl Write, l: usize, x: u64, prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_fixed(l, x, &mut out);
    writeln!(w, "encode_fixed {l} {x} {} {}", hex(prefix), hex(&out))
}

/// Comma-separated decimals; `-` for none.
fn nums(xs: &[u32]) -> String {
    if xs.is_empty() {
        return "-".to_string();
    }
    let v: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    v.join(",")
}

/// `shuffle <s> <r> <output>`: `output` is `jam_shuffle::shuffle(s, r)`, all `u32` lists.
fn shuffle_case(w: &mut impl Write, s: &[u32], r: &[u32]) -> io::Result<()> {
    let out = jam_shuffle::shuffle(s.to_vec(), r);
    writeln!(w, "shuffle {} {} {}", nums(s), nums(r), nums(&out))
}

/// `encode_nat <x> <prefix> <output>`: `output` is `prefix` after `encode_nat(x, _)`.
fn encode_nat_case(w: &mut impl Write, x: u64, prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_nat(x, &mut out);
    writeln!(w, "encode_nat {x} {} {}", hex(prefix), hex(&out))
}

/// `encode_var <b> <prefix> <output>`: `output` is `prefix` after `encode_var(b, _)`.
fn encode_var_case(w: &mut impl Write, b: &[u8], prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_var(b, &mut out);
    writeln!(w, "encode_var {} {} {}", hex(b), hex(prefix), hex(&out))
}

/// `encode_var_seq_u32 <xs> <prefix> <output>`, `xs` comma-separated (`-` if empty): `output` is
/// `prefix` after `encode_var_seq(xs, _)` with the `u32` instance of `Encode`.
fn encode_var_seq_u32_case(w: &mut impl Write, xs: &[u32], prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_var_seq(xs, &mut out);
    let list = if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    };
    writeln!(w, "encode_var_seq_u32 {list} {} {}", hex(prefix), hex(&out))
}

/// Blake2b-256 from the `blake2` crate, as the hash parameter of `jam_shuffle`.
struct Blake2b256;
impl jam_shuffle::Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}

/// `seq_from_hash <l> <h> <output>`: `output` is `seq_from_hash::<Blake2b256>(l, h)`.
fn seq_from_hash_case(w: &mut impl Write, l: usize, h: &[u8]) -> io::Result<()> {
    let out = jam_shuffle::seq_from_hash::<Blake2b256>(l, h);
    writeln!(w, "seq_from_hash {l} {} {}", hex(h), nums(&out))
}

/// `shuffle_hash <n> <h> <output>`: `output` is `shuffle_hash::<_, Blake2b256>([0, …, n−1], h)`.
fn shuffle_hash_case(w: &mut impl Write, n: usize, h: &[u8]) -> io::Result<()> {
    let s: Vec<u32> = (0..n as u32).collect();
    let out = jam_shuffle::shuffle_hash::<u32, Blake2b256>(s, h);
    writeln!(w, "shuffle_hash {n} {} {}", hex(h), nums(&out))
}

/// `decode_nat <bs> <pos> <result>`: `result` is `x,next` or `-` for `decode_nat(bs, pos)`.
fn decode_nat_case(w: &mut impl Write, bs: &[u8], pos: usize) -> io::Result<()> {
    let r = match jam_codec::decode_nat(bs, pos) {
        Some((x, p)) => format!("{x},{p}"),
        None => "-".to_string(),
    };
    writeln!(w, "decode_nat {} {pos} {r}", hex(bs))
}

fn main() -> io::Result<()> {
    let n: usize = std::env::args().nth(1).map_or(20_000, |s| s.parse().expect("N"));
    let mut w = BufWriter::new(io::stdout().lock());
    let mut rng = Lcg(0x6a61_6d2d_7273_2d76); // "jam-rs-v"

    // Boundaries: every length up to 17 against 0, 1, 2^k ± 1 and u64::MAX.
    let mut xs = vec![0u64, 1, u64::MAX];
    for k in 1..64 {
        xs.extend([(1u64 << k) - 1, 1u64 << k, (1u64 << k) + 1]);
    }
    for l in 0..=17 {
        for &x in &xs {
            encode_fixed_case(&mut w, l, x, &[])?;
        }
    }
    for &x in &xs {
        encode_nat_case(&mut w, x, &[])?;
    }
    // Random lengths, values and non-empty prefixes.
    for _ in 0..n {
        let l = (rng.next() % 20) as usize;
        let x = rng.spread();
        let plen = (rng.next() % 4) as usize;
        let prefix: Vec<u8> = (0..plen).map(|_| rng.next() as u8).collect();
        encode_fixed_case(&mut w, l, x, &prefix)?;
        encode_nat_case(&mut w, rng.spread(), &prefix)?;
    }
    // Octet strings and u32 sequences, including lengths across the 1- and 2-octet prefix bounds.
    for len in [0usize, 1, 2, 127, 128, 129, 300, 16383, 16384] {
        let b: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        encode_var_case(&mut w, &b, &[])?;
        let xs: Vec<u32> = (0..len.min(300)).map(|_| rng.next() as u32).collect();
        encode_var_seq_u32_case(&mut w, &xs, &[])?;
    }
    // Decoding: valid encodings at an offset, truncations, single-octet changes and random octets.
    for &x in &xs {
        let mut bs = vec![0x5a];
        jam_codec::encode_nat(x, &mut bs);
        for cut in 0..=bs.len() {
            decode_nat_case(&mut w, &bs[..cut], 1)?;
        }
    }
    for _ in 0..n / 2 {
        let mut bs: Vec<u8> = (0..(rng.next() % 3) as usize).map(|_| rng.next() as u8).collect();
        let pos = bs.len();
        jam_codec::encode_nat(rng.spread(), &mut bs);
        if rng.next() % 2 == 0 {
            let k = pos + (rng.next() as usize % (bs.len() - pos));
            bs[k] ^= 1 << (rng.next() % 8);
        }
        decode_nat_case(&mut w, &bs, pos)?;
        let junk: Vec<u8> = (0..(rng.next() % 11) as usize).map(|_| rng.next() as u8).collect();
        decode_nat_case(&mut w, &junk, 0)?;
    }
    for _ in 0..n / 10 {
        let plen = (rng.next() % 4) as usize;
        let prefix: Vec<u8> = (0..plen).map(|_| rng.next() as u8).collect();
        let len = (rng.next() % 200) as usize;
        let b: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        encode_var_case(&mut w, &b, &prefix)?;
        let xs: Vec<u32> = (0..len % 40).map(|_| rng.spread() as u32).collect();
        encode_var_seq_u32_case(&mut w, &xs, &prefix)?;
    }

    // shuffle: lengths 0..=40 over [0, 1, ...]; entropy that is short, exact or long, with values
    // near 0, near the lengths and near u32::MAX.
    for _ in 0..n / 10 {
        let len = (rng.next() % 41) as usize;
        let s: Vec<u32> = (0..len as u32).collect();
        let rlen = match rng.next() % 4 {
            0 => (rng.next() % (len as u64 + 1)) as usize,
            1 => len,
            _ => len + (rng.next() % 5) as usize,
        };
        let r: Vec<u32> = (0..rlen)
            .map(|_| match rng.next() % 3 {
                0 => (rng.next() % 50) as u32,
                1 => u32::MAX - (rng.next() % 50) as u32,
                _ => rng.next() as u32,
            })
            .collect();
        shuffle_case(&mut w, &s, &r)?;
    }

    // F.3 with Blake2b-256 (checked on the Lean side against jam-lean's own Blake2b): hashes of
    // length 0..=40 (32 is the paper's), sequence lengths across several 8-element blocks.
    for _ in 0..n / 100 {
        let hlen = match rng.next() % 3 {
            0 => 32,
            _ => (rng.next() % 41) as usize,
        };
        let h: Vec<u8> = (0..hlen).map(|_| rng.next() as u8).collect();
        let len = (rng.next() % 50) as usize;
        seq_from_hash_case(&mut w, len, &h)?;
        shuffle_hash_case(&mut w, len, &h)?;
    }
    w.flush()
}
