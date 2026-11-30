use crate::encode::header_hash;
use jam_hash::Blake2b256;
use jam_codec::{Encode, Header, Ticket};

/// A stand-in hash that returns the input's length (as 8 octets) and its last 24 octets, so a test
/// sees exactly which octets were hashed.
struct Probe;
impl Blake2b256 for Probe {
    fn hash256(m: &[u8]) -> [u8; 32] {
        let mut b = [0u8; 32];
        b[..8].copy_from_slice(&(m.len() as u64).to_le_bytes());
        let n = m.len().min(24);
        b[32 - n..].copy_from_slice(&m[m.len() - n..]);
        b
    }
}

fn header() -> Header {
    Header {
        parent: [1; 32],
        prior_state_root: [2; 32],
        extrinsic_hash: [3; 32],
        slot: 42,
        epoch_mark: None,
        winners_mark: Some(vec![Ticket { id: [4; 32], attempt: 1 }]),
        offenders_mark: vec![[5; 32]],
        author_index: 7,
        vrf_sig: [6; 96],
        seal_sig: [9; 96],
    }
}

fn encoding(h: &Header) -> Vec<u8> {
    let mut out = Vec::new();
    h.encode(&mut out);
    out
}

/// The hash covers the whole encoding, seal included (its last octets are the seal's).
#[test]
fn hashes_full_encoding() {
    let h = header();
    let e = encoding(&h);
    let r = header_hash::<Probe>(&h);
    assert_eq!(&r[..8], &(e.len() as u64).to_le_bytes());
    assert_eq!(&r[8..], &[9u8; 24]);
}

/// With the proved Blake2b, the result is Blake2b-256 of the encoding.
#[test]
fn blake2b_of_encoding() {
    let h = header();
    assert_eq!(header_hash::<jam_hash::Blake2b>(&h), jam_hash::Blake2b::hash256(&encoding(&h)));
}
