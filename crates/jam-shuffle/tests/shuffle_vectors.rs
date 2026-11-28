//! ℱ(s, h) (GP v0.8.1 eq. F.3) on every case of the davxy shuffle vectors
//! (`tests/vectors/shuffle_tests.json`, tag v0.8.0): the shuffle of [0, 1, …, input − 1] with the
//! case's 32-octet entropy must equal the case's output.
//!
//! The hash parameter is Blake2b-256 from the `blake2` crate (a dev-dependency only).

use blake2::digest::consts::U32;
use blake2::{Blake2b, Digest};
use jam_shuffle::{seq_from_hash, shuffle_hash, Hasher};

struct Blake2b256;
impl Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        Blake2b::<U32>::digest(m).into()
    }
}

struct Case {
    input: usize,
    entropy: Vec<u8>,
    output: Vec<u32>,
}

/// Parses the vector file's fixed shape: an array of `{"input": n, "entropy": "hex",
/// "output": [n, ...]}` objects. Panics on anything else.
fn parse(json: &str) -> Vec<Case> {
    let mut cases = Vec::new();
    for obj in json.split('{').skip(1) {
        let body = obj.split('}').next().expect("unterminated object");
        let field = |name: &str| -> &str {
            let key = format!("\"{name}\"");
            let start = body.find(&key).unwrap_or_else(|| panic!("missing {name}")) + key.len();
            let rest = body[start..].trim_start().strip_prefix(':').expect("colon").trim_start();
            rest
        };
        let input: usize = field("input")
            .split(|c: char| !c.is_ascii_digit())
            .next()
            .unwrap()
            .parse()
            .expect("input");
        let hex = field("entropy").strip_prefix('"').unwrap().split('"').next().unwrap();
        let entropy: Vec<u8> = (0..hex.len() / 2)
            .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"))
            .collect();
        let list = field("output").strip_prefix('[').unwrap().split(']').next().unwrap();
        let output: Vec<u32> = list
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| s.parse().expect("output"))
            .collect();
        cases.push(Case { input, entropy, output });
    }
    cases
}

#[test]
fn davxy_shuffle_vectors() {
    let json = include_str!("vectors/shuffle_tests.json");
    let cases = parse(json);
    assert!(!cases.is_empty());
    for (k, c) in cases.iter().enumerate() {
        assert_eq!(c.entropy.len(), 32, "case {k}: entropy is not 32 octets");
        assert_eq!(c.output.len(), c.input, "case {k}: malformed");
        let s: Vec<u32> = (0..c.input as u32).collect();
        assert_eq!(shuffle_hash::<u32, Blake2b256>(s, &c.entropy), c.output, "case {k}");
    }
    eprintln!("{} shuffle vectors pass", cases.len());
}

#[test]
fn seq_from_hash_shape() {
    // Q_l has l elements and its prefixes agree: element i depends only on h and i.
    let h = [7u8; 32];
    let long = seq_from_hash::<Blake2b256>(40, &h);
    assert_eq!(long.len(), 40);
    for l in 0..40 {
        assert_eq!(seq_from_hash::<Blake2b256>(l, &h), long[..l].to_vec());
    }
    // Element i is ℰ₄⁻¹ of octets 4i mod 32 .. of H(h ⌢ ℰ₄(⌊i/8⌋)).
    for (i, &x) in long.iter().enumerate() {
        let mut m = h.to_vec();
        m.extend_from_slice(&((i / 8) as u32).to_le_bytes());
        let d = Blake2b256::hash256(&m);
        let o = 4 * i % 32;
        assert_eq!(x, u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]));
    }
}
