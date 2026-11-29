//! The davxy authorizations STF vectors (tag v0.8.0, as pinned in jam-lean) against
//! `jam_authorization::authorizations`, for the tiny and the full chain: from the pre-state's pools
//! and queues, the input's slot and guarantees' (core, authorizer), the Rust must give the
//! post-state's pools. The queues φ′ are the post-state's (accumulation does not run in these
//! vectors, so they equal the pre-state's).
//!
//! jam-lean records no v0.8.1 change to §8 relative to v0.8.0, so the v0.8.0 expected outputs apply.

use jam_authorization::{authorizations, UsedAuth};
use jam_codec::Hash;
use jam_vectors::{arr, stf_dir, Json};
use std::fs;

fn hashes(j: &Json) -> Vec<Hash> {
    arr(j).iter().map(|h| h.hash()).collect()
}

fn lists(j: &Json) -> Vec<Vec<Hash>> {
    arr(j).iter().map(hashes).collect()
}

/// (core count C, pool size O) of each chain.
fn params(chain: &str) -> (usize, usize) {
    match chain {
        "tiny" => (2, 8),
        _ => (341, 8),
    }
}

#[test]
fn authorizations_vectors() {
    let mut n = 0;
    for chain in ["tiny", "full"] {
        let (cores, o) = params(chain);
        let mut names: Vec<_> = fs::read_dir(stf_dir("authorizations", chain))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "json"))
            .collect();
        names.sort();
        assert!(!names.is_empty(), "{chain}: no vectors");
        for path in names {
            let j = Json::parse(&fs::read_to_string(&path).unwrap()).unwrap();
            let input = j.get("input");
            let pre = j.get("pre_state");
            let post = j.get("post_state");
            let used: Vec<UsedAuth> = arr(input.get("auths"))
                .iter()
                .map(|a| UsedAuth { core: a.get("core").u64() as u16, authorizer: a.get("auth_hash").hash() })
                .collect();
            let got = authorizations(
                cores,
                o,
                &lists(pre.get("auth_pools")),
                &lists(post.get("auth_queues")),
                input.get("slot").u64() as u32,
                &used,
            );
            assert_eq!(got, lists(post.get("auth_pools")), "{}", path.display());
            n += 1;
        }
    }
    assert!(n >= 6);
}
