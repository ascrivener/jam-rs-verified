//! The protocol edges of the target that do not need a chain state: the handshake's features, the
//! encodings the fuzz-proto README gives, framing, and the cases where the session must close.
//! The full sessions (Initialize, ImportBlock, forks, GetState) are checked against jam-fuzzing's
//! recorded 0.8.1 sessions: `session_examples` below when `JAM_FUZZ_EXAMPLES` is set, and through
//! the socket with minifuzz in the Target workflow.

use jam_rs_target::params::{fuzz, tiny};
use jam_rs_target::session::{Level, Session};
use jam_rs_target::wire::{encode_response, read_message, write_message, Response};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// A fuzzer `PeerInfo` offering `features` (fuzz v1, jam 0.8.1, app 0.1.25 "fuzzer").
fn peer_info(features: u32) -> Vec<u8> {
    let mut m = vec![0, 1];
    m.extend_from_slice(&features.to_le_bytes());
    m.extend_from_slice(&[0, 8, 1, 0, 1, 25, 6]);
    m.extend_from_slice(b"fuzzer");
    m
}

fn features_of(reply: &[u8]) -> u32 {
    assert_eq!(reply[0], 0, "a PeerInfo reply");
    u32::from_le_bytes([reply[2], reply[3], reply[4], reply[5]])
}

#[test]
fn handshake_intersects_features() {
    let p = tiny();
    let srs = jam_rs_target::srs();
    for (offered, agreed) in [(0u32, 0u32), (1, 1), (2, 2), (3, 3), (4, 0), (7, 3), (u32::MAX, 3)] {
        let mut s = Session::new(&p, &srs, Level::Error, 0);
        let r = s.handle(&peer_info(offered)).expect("a reply");
        assert_eq!(features_of(&r), agreed, "offered {offered:#x}");
        // fuzz version 1, jam version 0.8.1
        assert_eq!(r[1], 1);
        assert_eq!(&r[6..9], &[0, 8, 1]);
    }
}

/// The README's encodings of `StateRoot` and `Error`.
#[test]
fn readme_encodings() {
    let root = unhex("4559342d3a32a8cbc3c46399a80753abff8bf785aa9d6f623e0de045ba6701fe");
    let mut h = [0u8; 32];
    h.copy_from_slice(&root);
    assert_eq!(
        encode_response(&Response::StateRoot(h)),
        unhex("024559342d3a32a8cbc3c46399a80753abff8bf785aa9d6f623e0de045ba6701fe")
    );
    let m = "Chain error: block execution failure: preimages error: preimage not required";
    assert_eq!(
        encode_response(&Response::Error(m.to_string())),
        unhex("ff4c436861696e206572726f723a20626c6f636b20657865637574696f6e206661696c7572653a20707265696d61676573206572726f723a20707265696d616765206e6f74207265717569726564")
    );
    let mut k = [0u8; 31];
    k[0] = 7;
    assert_eq!(encode_response(&Response::State(vec![(k, vec![1, 2])])), {
        let mut v = vec![5, 1];
        v.extend_from_slice(&k);
        v.extend_from_slice(&[2, 1, 2]);
        v
    });
}

/// The README's fuzzer `PeerInfo` decodes, and the reply never carries a bit it did not offer.
#[test]
fn readme_peer_info() {
    let p = tiny();
    let srs = jam_rs_target::srs();
    let mut s = Session::new(&p, &srs, Level::Error, 0);
    let r = s.handle(&unhex("0001020000000007000001190666757a7a6572")).expect("a reply");
    assert_eq!(features_of(&r), 2);
}

#[test]
fn closes_on_malformed_or_unexpected() {
    let p = tiny();
    let srs = jam_rs_target::srs();
    let cases: Vec<(&str, Vec<u8>)> = vec![
        ("empty", vec![]),
        ("unknown tag", vec![9]),
        ("a response tag", vec![2; 33]),
        ("RefineBundle (feature not offered)", vec![6, 0]),
        ("truncated PeerInfo", peer_info(3)[..5].to_vec()),
        ("PeerInfo with trailing octets", {
            let mut m = peer_info(3);
            m.push(0);
            m
        }),
        ("GetState for an unknown header", {
            let mut m = vec![4];
            m.extend_from_slice(&[0xab; 32]);
            m
        }),
        ("an ImportBlock that does not decode", vec![3, 0, 1, 2]),
        ("an Initialize whose header does not decode", vec![1, 0]),
    ];
    for (what, msg) in cases {
        let mut s = Session::new(&p, &srs, Level::Error, 0);
        assert!(s.handle(&msg).is_none(), "{what}: the session must close");
    }
}

#[test]
fn framing() {
    let mut buf = Vec::new();
    write_message(&mut buf, &[1, 2, 3]).unwrap();
    write_message(&mut buf, &[]).unwrap();
    assert_eq!(&buf[..4], &[3, 0, 0, 0]);
    let mut r = &buf[..];
    assert_eq!(read_message(&mut r).unwrap(), Some(vec![1, 2, 3]));
    assert_eq!(read_message(&mut r).unwrap(), Some(vec![]));
    assert_eq!(read_message(&mut r).unwrap(), None);
    // a truncated length prefix or body is an error, not a clean end
    assert!(read_message(&mut &[3u8, 0][..]).is_err());
    assert!(read_message(&mut &[3u8, 0, 0, 0, 1][..]).is_err());
    // a length beyond the limit is refused before allocating
    assert!(read_message(&mut &[0xffu8, 0xff, 0xff, 0xff][..]).is_err());
}

/// jam-fuzzing's recorded GP v0.8.1 sessions, replayed in-process (set `JAM_FUZZ_EXAMPLES` to
/// `fuzz-proto/examples/0.8.1`; `scripts/fetch-jam-fuzzing.sh` fetches them). They are recorded on
/// the `fuzz` spec (jam-fuzzing PR 237).
#[test]
#[ignore = "needs JAM_FUZZ_EXAMPLES (jam-fuzzing fuzz-proto/examples/0.8.1 at 1b85472)"]
fn session_examples() {
    let dir = std::path::PathBuf::from(std::env::var("JAM_FUZZ_EXAMPLES").expect("set JAM_FUZZ_EXAMPLES"));
    let p = fuzz();
    let srs = jam_rs_target::srs();
    for sub in ["no_forks", "forks"] {
        let r = jam_rs_target::replay(&dir.join(sub), &p, &srs, Level::Error).unwrap();
        assert!(r.mismatches.is_empty(), "{sub}: {:?}", r.mismatches);
        assert_eq!(r.as_recorded, r.requests);
        assert!(r.requests > 100, "{sub}: {} requests", r.requests);
    }
}
