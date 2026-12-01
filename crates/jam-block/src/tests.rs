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

mod anchor {
    use super::{header, Probe};
    use crate::anchor::ancestry;
    use crate::encode::header_hash;
    use jam_codec::{Header, HashSet, RefineContext};
    use jam_reports::LookupAnchor;

    fn hdr(slot: u32, parent: [u8; 32], root: [u8; 32]) -> Header {
        let mut h = header();
        h.slot = slot;
        h.parent = parent;
        h.prior_state_root = root;
        // `Probe` hashes only the last 24 octets (the seal), so give each slot its own seal.
        h.seal_sig = [slot as u8; 96];
        h
    }

    fn ctx(slot: u32, hash: [u8; 32], root: [u8; 32]) -> RefineContext {
        RefineContext {
            anchor_hash: [0; 32],
            anchor_slot: 0,
            anchor_state_root: [0; 32],
            anchor_acc_out_log: [0; 32],
            lookup_anchor_hash: hash,
            lookup_anchor_slot: slot,
            lookup_anchor_state_root: root,
            prerequisites: HashSet::empty(),
        }
    }

    /// Anchor `a` (slot 10), its retained child `b` (prior state root 7s), and the block's header `c`.
    fn chain() -> (Vec<Header>, Header, [u8; 32]) {
        let a = hdr(10, [0; 32], [0; 32]);
        let ha = header_hash::<Probe>(&a);
        let b = hdr(11, ha, [7; 32]);
        let hb = header_hash::<Probe>(&b);
        let c = hdr(12, hb, [8; 32]);
        (vec![a, b], c, ha)
    }

    #[test]
    fn known_when_all_four_match() {
        let (anc, c, ha) = chain();
        assert!(ancestry::<Probe>(&anc, &c).known(&ctx(10, ha, [7; 32])));
    }

    #[test]
    fn rejects_wrong_slot_alone() {
        let (anc, c, ha) = chain();
        assert!(!ancestry::<Probe>(&anc, &c).known(&ctx(11, ha, [7; 32])));
    }

    #[test]
    fn rejects_wrong_hash_alone() {
        let (anc, c, _) = chain();
        assert!(!ancestry::<Probe>(&anc, &c).known(&ctx(10, [9; 32], [7; 32])));
    }

    #[test]
    fn rejects_wrong_state_root_alone() {
        let (anc, c, ha) = chain();
        assert!(!ancestry::<Probe>(&anc, &c).known(&ctx(10, ha, [8; 32])));
    }

    /// Without its child `b`, the anchor `a` is not known, though slot and hash match.
    #[test]
    fn rejects_missing_child_alone() {
        let (mut anc, c, ha) = chain();
        anc.pop();
        assert!(!ancestry::<Probe>(&anc, &c).known(&ctx(10, ha, [7; 32])));
    }

    /// The block's own header counts as a child: the parent can be a lookup anchor.
    #[test]
    fn own_header_is_a_child() {
        let (anc, c, _) = chain();
        let hb = header_hash::<Probe>(&anc[1]);
        assert!(ancestry::<Probe>(&anc, &c).known(&ctx(11, hb, [8; 32])));
    }

    /// The block's own header counts as an anchor too (it has no child here, so it is not known
    /// unless one is retained; this checks the `own` branch of the outer search is reached).
    #[test]
    fn own_header_as_anchor_needs_a_child() {
        let (anc, c, _) = chain();
        let hc = header_hash::<Probe>(&c);
        assert!(!ancestry::<Probe>(&anc, &c).known(&ctx(12, hc, [8; 32])));
    }
}
