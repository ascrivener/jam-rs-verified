//! M (GP Appendix D) on every case of the davxy trie vectors (`trie/trie.json` of tag v0.8.0, as
//! pinned in jam-lean), fetched into `vendor/jam-test-vectors` by `scripts/fetch-vectors.sh`.
//!
//! The vectors' keys are 32 octets; the paper's state keys are 31 (GP §D.1). As in jam-lean's
//! trie test, the first 31 octets of each key are used, after checking that no two keys of a case
//! share them. Entries are passed in ascending key order, the order of the dictionary.

use jam_trie::{root, root_sorted, Entry, Hasher, SortedEntries};

/// Blake2b-256 (RustCrypto's `blake2`, a test-only dependency): the hash jam-lean's trie uses.
struct Blake2b256;

impl Hasher for Blake2b256 {
    fn hash256(data: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(data).into()
    }
}

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd hex length");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The quoted strings of `s`, in order (the vectors hold no escapes).
fn strings(s: &str) -> Vec<&str> {
    s.split('"').skip(1).step_by(2).collect()
}

/// The cases of `trie.json`: each an object `{"input": {key: value, …}, "output": root}`.
fn cases(json: &str) -> Vec<(Vec<(Vec<u8>, Vec<u8>)>, Vec<u8>)> {
    let mut out = Vec::new();
    for part in json.split("\"input\"").skip(1) {
        let (input, rest) = part.split_once('}').expect("input object");
        let s = strings(input);
        assert!(s.len() % 2 == 0);
        let entries = s.chunks(2).map(|kv| (unhex(kv[0]), unhex(kv[1]))).collect();
        let o = strings(rest);
        assert_eq!(o[0], "output");
        out.push((entries, unhex(o[1])));
    }
    out
}

#[test]
fn blake2b_known_answers() {
    // Blake2b-256 of the empty string and of "abc".
    assert_eq!(
        Blake2b256::hash256(b"").to_vec(),
        unhex("0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8")
    );
    assert_eq!(
        Blake2b256::hash256(b"abc").to_vec(),
        unhex("bddd813c634239723171ef3fee98579b94964e3bb1cb3e427262c8c068d52319")
    );
}

#[test]
fn trie_vectors() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vendor/jam-test-vectors/trie/trie.json");
    let json = std::fs::read_to_string(&path).unwrap_or_else(|_| {
        panic!("test vectors missing: run scripts/fetch-vectors.sh ({})", path.display())
    });
    let json = json.as_str();
    let cases = cases(json);
    assert_eq!(cases.len(), json.matches("\"output\"").count());
    assert!(!cases.is_empty());
    for (i, (entries, expected)) in cases.iter().enumerate() {
        let mut d: Vec<Entry> = entries
            .iter()
            .map(|(k, v)| {
                assert_eq!(k.len(), 32, "case {i}: key length");
                (k[..31].try_into().unwrap(), v.clone())
            })
            .collect();
        d.sort();
        for w in d.windows(2) {
            assert!(w[0].0 < w[1].0, "case {i}: two keys share their first 31 octets");
        }
        assert_eq!(root::<Blake2b256>(&d).to_vec(), *expected, "case {i}");
        let s = SortedEntries::from_sorted(d.clone()).expect("sorted");
        assert_eq!(root_sorted::<Blake2b256>(&s).to_vec(), *expected, "case {i} (SortedEntries)");
        // Negative: the same entries out of order are rejected, and `root` of them, which hashes
        // what it is given, generally differs from the dictionary's root.
        if d.len() >= 2 {
            let mut rev = d.clone();
            rev.reverse();
            assert!(SortedEntries::from_sorted(rev.clone()).is_none(), "case {i}: reversed accepted");
        }
    }
}
