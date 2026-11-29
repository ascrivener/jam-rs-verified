//! ℰ_C and ℛ (GP v0.8.1 Appendix H) on every davxy erasure vector (`tests/vectors`, tag v0.8.0),
//! tiny (6 validators) and full (1023), as jam-lean's `Tests/ErasureTest.lean` runs them: data whose
//! length is not a multiple of 2·R(v) is first padded with zeroes; `encode` must give the vector's
//! shards exactly, and `recover` must give the padded data back from the last R(v) shards and from
//! the R(v) lowest odd-indexed ones.

use jam_erasure::{encode, original_shards, recover};
use std::path::Path;

fn hex(s: &str) -> Vec<u8> {
    let s = s
        .trim()
        .trim_matches('"')
        .strip_prefix("0x")
        .expect("0x prefix");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// Parses the fixed shape `{"data": "0x…", "shards": ["0x…", …]}`. Panics on anything else.
fn parse(json: &str) -> (Vec<u8>, Vec<Vec<u8>>) {
    let after = |key: &str| json.split(&format!("\"{key}\"")).nth(1).expect(key);
    let data = hex(after("data").split(['"']).nth(1).unwrap());
    let list = after("shards");
    let body = &list[list.find('[').unwrap() + 1..list.find(']').unwrap()];
    let shards = body
        .split(',')
        .filter(|s| !s.trim().is_empty())
        .map(hex)
        .collect();
    (data, shards)
}

fn run(dir: &str, v: usize) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/vectors")
        .join(dir);
    let d = original_shards(v);
    let mut n = 0;
    for entry in std::fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let (mut data, shards) = parse(&std::fs::read_to_string(&path).unwrap());
        data.resize(data.len() + (2 * d - data.len() % (2 * d)) % (2 * d), 0);
        let got = encode(v, &data).expect("encode rejected the data");
        assert_eq!(got.len(), v, "{path:?}");
        assert_eq!(got, shards, "{path:?}: shards differ");
        let last: Vec<(Vec<u8>, usize)> = (v - d..v).map(|j| (got[j].clone(), j)).collect();
        let odd: Vec<(Vec<u8>, usize)> = (0..v)
            .filter(|j| j % 2 == 1)
            .take(d)
            .map(|j| (got[j].clone(), j))
            .collect();
        assert_eq!(
            recover(v, &last).as_ref(),
            Some(&data),
            "{path:?}: recover from the last R(v)"
        );
        assert_eq!(
            recover(v, &odd).as_ref(),
            Some(&data),
            "{path:?}: recover from odd indices"
        );
        n += 1;
    }
    assert!(n > 0, "no vectors in {dir:?}");
}

#[test]
fn tiny() {
    run("tiny", 6);
}

#[test]
fn full() {
    run("full", 1023);
}
