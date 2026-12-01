//! The davxy Safrole STF vectors (tag v0.8.0, as pinned in jam-lean) against `jam_safrole::safrole`,
//! for the tiny and the full chain.
//!
//! From the pre-state's τ, η, λ, κ, γ_P, ι, γ_A, γ_S and γ_Z and the input's slot, entropy
//! 𝒴(𝐇_V), tickets extrinsic and ψ′_O, the Rust must give the output (𝐇_E and 𝐇_W, or the error by
//! the vectors' name) and the whole posterior state (on an error, the state is unchanged).
//!
//! The cryptography. Blake2b (η′_0, the fallback keys Z) is jam-hash's proved `Blake2b`. The ring
//! VRF is a closed-world oracle built from each chain's vectors, as in jam-lean's model run
//! (`Tests/SafroleHarness.lean`):
//! - the ring root 𝒪 maps the Bandersnatch keys of each epoch-changing success vector's γ′_P to its
//!   γ′_Z;
//! - ring verification is true exactly on the (γ′_Z, `$jam_ticket_seal` ⌢ η′_2 ⌢ attempt, proof)
//!   triples of the tickets some vector accepts, with an empty message;
//! - 𝒴 maps each such proof to its identifier: the identifiers of γ′_A not in γ_A (on an epoch
//!   change, all of γ′_A), in the extrinsic's order (GP §6.7 requires 𝐧 ⊆ γ′_A).
//!
//! So the vectors check every part of §6 that is not cryptography: rotation and Φ, η, the fallback
//! keys, the markers, the merge into γ′_A, the extrinsic's conditions and the errors' order. They also
//! check that the Rust asks the ring the right questions: a wrong root, context or key list misses the
//! table. They do not check Bandersnatch arithmetic.
//!
//! Why not the proved ring instance (`jam_safrole::instances::Ring`): these vectors were made with
//! the GP v0.8.0 ring VRF, and the proved instance is v0.8.1's. Under it, none of the vectors' ticket
//! proofs verifies and no epoch change's γ′_Z matches. davxy publishes no v0.8.1 Safrole vectors
//! yet. The v0.8.1 ring itself is checked against the Draft 35 ring vectors in
//! `crates/jam-safrole/tests/instances.rs`.
//!
//! Vector edit dictated by GP v0.8.1 (#543), the same edit as jam-lean's `nullTo081`: Φ replaces an
//! offender's key by the null key 𝕂^∅, whose Ed25519 component is [2, 0, …], where v0.8.0's null key
//! was all zeros. So in a vector that expects success, each key of the expected γ′_P (and of the
//! expected 𝐇_E) at an index where Φ nulls ι's key is replaced by 𝕂^∅ (only on an epoch change,
//! when Φ runs). This changes
//! `enact-epoch-change-with-padding-1` (tiny and full).

use jam_codec::{EpochMark, Hash, Ticket, TicketProof, ValidatorKey};
use jam_hash::{Blake2b, Sha512Impl};
use jam_safrole::instances::Vrf;
use jam_safrole::{
    key_bs, key_ed, null_key, safrole, BsRing, Params, SafroleError, SafroleInput, SafroleOutput,
    SafroleState, SealKeys,
};
use jam_vectors::{arr, stf_dir, Json};
use std::fs;
use std::path::PathBuf;

/// (root, context, proof, identifier).
type Accepted = (Vec<u8>, Vec<u8>, Vec<u8>, Hash);

/// An epoch marker as comparable values.
type Mark = Option<(Hash, Hash, Vec<(Hash, Hash)>)>;

/// The ring VRF oracle of one chain (see the module doc).
#[derive(Default)]
struct Oracle {
    /// (Bandersnatch keys, ring root).
    roots: Vec<(Vec<Hash>, Vec<u8>)>,
    /// (root, context, proof, identifier) of each accepted ticket.
    tickets: Vec<Accepted>,
}

impl BsRing for Oracle {
    fn ring_root(&self, keys: &[[u8; 32]]) -> Vec<u8> {
        match self.roots.iter().find(|(k, _)| k[..] == keys[..]) {
            Some((_, r)) => r.clone(),
            None => panic!("ring root asked of a key list no vector gives"),
        }
    }

    fn ring_verify(&self, root: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> bool {
        msg.is_empty()
            && self
                .tickets
                .iter()
                .any(|(r, c, p, _)| r[..] == *root && c[..] == *ctx && p[..] == *proof)
    }

    fn ring_output(&self, proof: &[u8]) -> [u8; 32] {
        match self.tickets.iter().find(|(_, _, p, _)| p[..] == *proof) {
            Some((_, _, _, id)) => *id,
            None => panic!("𝒴 asked of a proof no vector accepts"),
        }
    }
}

fn input(j: &Json, offenders: &[Hash]) -> SafroleInput {
    SafroleInput {
        slot: j.get("slot").u64() as u32,
        entropy: j.get("entropy").hash(),
        tickets: arr(j.get("extrinsic"))
            .iter()
            .map(|t| TicketProof {
                attempt: t.get("attempt").u64() as u8,
                proof: t
                    .get("signature")
                    .bytes()
                    .try_into()
                    .expect("784-octet ring proof"),
            })
            .collect(),
        offenders: offenders.to_vec(),
    }
}

/// The chain's vector files, sorted.
fn vector_files(chain: &str) -> Vec<PathBuf> {
    let mut names: Vec<_> = fs::read_dir(stf_dir("safrole", chain))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .collect();
    names.sort();
    assert!(!names.is_empty(), "{chain}: no vectors");
    names
}

/// The oracle of a chain, from its success vectors.
fn oracle(chain: &str, epoch_len: u32) -> Oracle {
    let mut o = Oracle::default();
    for path in vector_files(chain) {
        let j = Json::parse(&fs::read_to_string(&path).unwrap()).unwrap();
        if j.get("output").variant().0 != "ok" {
            continue;
        }
        let pre = state(j.get("pre_state"));
        let post = state(j.get("post_state"));
        let change = post.tau / epoch_len > pre.tau / epoch_len;
        if change {
            // each key's Bandersnatch component, its first 32 octets (GP eq. `valkeys`)
            let keys = post
                .pending
                .iter()
                .map(|k| k[..32].try_into().unwrap())
                .collect();
            o.roots.push((keys, post.ring_root.clone()));
        }
        let new: Vec<Hash> = post
            .accumulator
            .iter()
            .filter(|t| change || !pre.accumulator.iter().any(|u| u.id == t.id))
            .map(|t| t.id)
            .collect();
        let ext = arr(j.get("input").get("extrinsic"));
        assert_eq!(
            new.len(),
            ext.len(),
            "{}: every new ticket kept",
            path.display()
        );
        for (t, id) in ext.iter().zip(new) {
            // `$jam_ticket_seal` ⌢ η′_2 ⌢ attempt, written out here rather than through the Rust's
            // `ticket_context`, so the oracle does not inherit a mistake of the code under test
            let mut ctx = b"jam_ticket_seal".to_vec();
            ctx.extend_from_slice(&post.eta[2]);
            ctx.push(t.get("attempt").u64() as u8);
            o.tickets
                .push((post.ring_root.clone(), ctx, t.get("signature").bytes(), id));
        }
    }
    o
}

fn key(j: &Json) -> ValidatorKey {
    let mut k = [0u8; 336];
    let mut o = 0;
    for (f, n) in [
        ("bandersnatch", 32),
        ("ed25519", 32),
        ("bls", 144),
        ("metadata", 128),
    ] {
        let b = j.get(f).bytes();
        assert_eq!(b.len(), n, "{f}");
        k[o..o + n].copy_from_slice(&b);
        o += n;
    }
    k
}

fn keys(j: &Json) -> Vec<ValidatorKey> {
    arr(j).iter().map(key).collect()
}

fn tickets(j: &Json) -> Vec<Ticket> {
    arr(j)
        .iter()
        .map(|t| Ticket {
            id: t.get("id").hash(),
            attempt: t.get("attempt").u64() as u8,
        })
        .collect()
}

fn hashes(j: &Json) -> Vec<Hash> {
    arr(j).iter().map(|h| h.hash()).collect()
}

fn seal_keys(j: &Json) -> SealKeys {
    let (k, v) = j.variant();
    match k {
        "tickets" => SealKeys::Tickets(tickets(v)),
        "keys" => SealKeys::Keys(hashes(v)),
        _ => panic!("γ_S variant {k}"),
    }
}

fn state(j: &Json) -> SafroleState {
    let eta = hashes(j.get("eta"));
    SafroleState {
        tau: j.get("tau").u64() as u32,
        eta: [eta[0], eta[1], eta[2], eta[3]],
        prev: keys(j.get("lambda")),
        active: keys(j.get("kappa")),
        pending: keys(j.get("gamma_k")),
        staging: keys(j.get("iota")),
        accumulator: tickets(j.get("gamma_a")),
        seal_keys: seal_keys(j.get("gamma_s")),
        ring_root: j.get("gamma_z").bytes(),
    }
}

/// A state as comparable values (the ticket and key lists by their fields).
type Key = (
    u32,
    [Hash; 4],
    [Vec<Vec<u8>>; 4],
    Vec<(Hash, u8)>,
    (bool, Vec<(Hash, u8)>, Vec<Hash>),
    Vec<u8>,
);

fn tk(ts: &[Ticket]) -> Vec<(Hash, u8)> {
    ts.iter().map(|t| (t.id, t.attempt)).collect()
}

fn state_key(s: &SafroleState) -> Key {
    let ks = |v: &[ValidatorKey]| v.iter().map(|k| k.to_vec()).collect::<Vec<_>>();
    let seal = match &s.seal_keys {
        SealKeys::Tickets(t) => (true, tk(t), Vec::new()),
        SealKeys::Keys(k) => (false, Vec::new(), k.clone()),
    };
    (
        s.tau,
        s.eta,
        [ks(&s.prev), ks(&s.active), ks(&s.pending), ks(&s.staging)],
        tk(&s.accumulator),
        seal,
        s.ring_root.clone(),
    )
}

fn mark_key(m: &Option<EpochMark>) -> Mark {
    m.as_ref().map(|m| {
        (
            m.entropy,
            m.tickets_entropy,
            m.validators
                .iter()
                .map(|v| (v.bandersnatch, v.ed25519))
                .collect(),
        )
    })
}

fn json_mark(j: &Json) -> Mark {
    match j {
        Json::Null => None,
        _ => Some((
            j.get("entropy").hash(),
            j.get("tickets_entropy").hash(),
            arr(j.get("validators"))
                .iter()
                .map(|v| (v.get("bandersnatch").hash(), v.get("ed25519").hash()))
                .collect(),
        )),
    }
}

fn json_tmark(j: &Json) -> Option<Vec<(Hash, u8)>> {
    match j {
        Json::Null => None,
        _ => Some(tk(&tickets(j))),
    }
}

fn err_name(e: &SafroleError) -> &'static str {
    match e {
        SafroleError::BadSlot => "bad_slot",
        SafroleError::UnexpectedTicket => "unexpected_ticket",
        SafroleError::BadTicketOrder => "bad_ticket_order",
        SafroleError::BadTicketProof => "bad_ticket_proof",
        SafroleError::BadTicketAttempt => "bad_ticket_attempt",
        SafroleError::DuplicateTicket => "duplicate_ticket",
        SafroleError::UselessTicket => "useless_ticket",
    }
}

/// (𝖤, 𝖸, 𝖪) of each chain.
fn chain_params(chain: &str) -> Params {
    match chain {
        "tiny" => Params {
            epoch_len: 12,
            tail_start: 10,
            max_block_tickets: 3,
        },
        _ => Params {
            epoch_len: 600,
            tail_start: 500,
            max_block_tickets: 16,
        },
    }
}

#[test]
fn safrole_vectors() {
    let (mut n, mut edited) = (0, Vec::new());
    for chain in ["tiny", "full"] {
        let params = chain_params(chain);
        let ring = oracle(chain, params.epoch_len);
        for path in vector_files(chain) {
            let name = path.display().to_string();
            let j = Json::parse(&fs::read_to_string(&path).unwrap()).unwrap();
            let pre = j.get("pre_state");
            let offenders = hashes(pre.get("post_offenders"));
            let i = input(j.get("input"), &offenders);
            let s0 = state(pre);
            let s0_key = state_key(&s0);
            let iota = keys(pre.get("iota"));
            // v0.8.1's 𝕂^∅ at the indices where Φ nulls ι's key (see the module doc)
            let nulled: Vec<bool> = iota
                .iter()
                .map(|k| offenders.contains(&key_ed(k)))
                .collect();
            let got = safrole::<Blake2b, Vrf<Sha512Impl>, Oracle>(&ring, &params, s0, &i);
            let (out_k, out) = j.get("output").variant();
            let mut post = state(j.get("post_state"));
            let got_key = match got {
                Ok((
                    s1,
                    SafroleOutput {
                        epoch_mark,
                        tickets_mark,
                    },
                )) => {
                    assert_eq!(out_k, "ok", "{name}: Rust ok, expected {out_k}");
                    let mut em = json_mark(out.get("epoch_mark"));
                    let nk = null_key();
                    for (idx, &z) in nulled.iter().enumerate() {
                        if z && em.is_some() {
                            assert_eq!(post.pending[idx], [0u8; 336], "{name}: v0.8.0 null key");
                            post.pending[idx] = nk;
                            edited.push(format!(
                                "{chain}/{}",
                                path.file_name().unwrap().to_str().unwrap()
                            ));
                            if let Some(m) = em.as_mut() {
                                m.2[idx] = (key_bs(&nk), key_ed(&nk));
                            }
                        }
                    }
                    assert_eq!(mark_key(&epoch_mark), em, "{name}: H_E");
                    assert_eq!(
                        tickets_mark.as_deref().map(tk),
                        json_tmark(out.get("tickets_mark")),
                        "{name}: H_W"
                    );
                    state_key(&s1)
                }
                Err(e) => {
                    assert_eq!(
                        out_k,
                        "err",
                        "{name}: Rust err {}, expected ok",
                        err_name(&e)
                    );
                    assert_eq!(err_name(&e), out.str(), "{name}: error");
                    s0_key
                }
            };
            let want = state_key(&post);
            assert_eq!(got_key.0, want.0, "{name}: τ′");
            assert_eq!(got_key.1, want.1, "{name}: η′");
            assert_eq!(got_key.2, want.2, "{name}: λ′, κ′, γ′_P, ι′");
            assert_eq!(got_key.3, want.3, "{name}: γ′_A");
            assert_eq!(got_key.4, want.4, "{name}: γ′_S");
            assert_eq!(got_key.5, want.5, "{name}: γ′_Z");
            n += 1;
        }
    }
    assert!(n >= 40);
    edited.dedup();
    assert_eq!(
        edited,
        [
            "tiny/enact-epoch-change-with-padding-1.json",
            "full/enact-epoch-change-with-padding-1.json"
        ],
        "the v0.8.1 null-key edit applies where jam-lean's does"
    );
}
