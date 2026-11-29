//! The davxy Safrole STF vectors (tag v0.8.0, as pinned in jam-lean) against `jam_safrole::safrole`,
//! for the tiny and the full chain, with a closed-world oracle for the ring VRF, as jam-lean's
//! `Tests/SafroleHarness.lean` does:
//!
//! * Ring VRF verification accepts exactly the (root, context, proof) triples of tickets that some
//!   vector accepts. The new tickets' identifiers are those of γ′_A not in γ_A (or, on an epoch
//!   change, all of γ′_A), in the extrinsic's order. The root is the posterior γ′_Z, and the context
//!   is `$jam_ticket_seal ⌢ η′_2 ⌢ e`.
//! * Y maps each such proof to that identifier; O maps γ′_P's Bandersnatch keys to γ′_Z for each
//!   accepted vector that changes epoch.
//!
//! So the vectors check every part of §6 that is not cryptography: rotation and Φ, η, F and Z, the
//! markers, the merge into γ′_A, and the extrinsic's conditions. They also check that the Rust asks
//! the primitives the right questions (root, context, empty message). They check no Bandersnatch
//! arithmetic. Blake2b is jam-hash's proved `Blake2b`.
//!
//! GP v0.8.1 (#543) changed the null key 𝕂^∅ (Ed25519 component [2, 0, …] instead of zeros). As in
//! jam-lean (`nullTo081`), each expected γ′_P key and H_E Ed25519 key at an index where Φ nulls ι's
//! key, which the v0.8.0 vector gives as zeros, is replaced by 𝕂^∅. This affects
//! `enact-epoch-change-with-padding-1`.

use jam_codec::{EpochMark, Hash, Ticket, TicketProof, ValidatorKey};
use jam_safrole::{
    key_bs, key_ed, null_key, safrole, BsRing, BsVrf, Params, SafroleError, SafroleInput,
    SafroleState, SealKeys,
};
use jam_vectors::{arr, stf_dir, Json};
use std::cell::RefCell;
use std::fs;

/// The oracle's tables.
#[derive(Default)]
struct Oracle {
    valid: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>,
    out: Vec<(Vec<u8>, Hash)>,
    roots: Vec<(Vec<[u8; 32]>, Vec<u8>)>,
}

thread_local! {
    static ORACLE: RefCell<Oracle> = RefCell::new(Oracle::default());
}

struct OracleRing;
impl BsRing for OracleRing {
    fn ring_root(&self, keys: &[[u8; 32]]) -> Vec<u8> {
        ORACLE.with(|o| {
            o.borrow()
                .roots
                .iter()
                .find(|(k, _)| k.as_slice() == keys)
                .map(|(_, r)| r.clone())
                .unwrap_or_default()
        })
    }
    fn ring_verify(&self, root: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> bool {
        msg.is_empty()
            && ORACLE.with(|o| {
                o.borrow()
                    .valid
                    .iter()
                    .any(|(r, c, p)| r == root && c == ctx && p == proof)
            })
    }
    fn ring_output(&self, proof: &[u8]) -> [u8; 32] {
        ORACLE.with(|o| {
            o.borrow()
                .out
                .iter()
                .find(|(p, _)| p == proof)
                .map(|(_, h)| *h)
                .unwrap_or([0; 32])
        })
    }
}

/// The singly-contextualized VRF is unused by `safrole` (the vectors give 𝒴(H_V) directly).
struct NoVrf;
impl BsVrf for NoVrf {
    fn bs_verify(_: &[u8], _: &[u8], _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn bs_output(_: &[u8]) -> [u8; 32] {
        [0; 32]
    }
}

fn params(chain: &str) -> Params {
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

fn vkey(j: &Json) -> ValidatorKey {
    let mut k = [0u8; 336];
    let mut b = j.get("bandersnatch").bytes();
    b.extend(j.get("ed25519").bytes());
    b.extend(j.get("bls").bytes());
    b.extend(j.get("metadata").bytes());
    k.copy_from_slice(&b);
    k
}

fn vkeys(j: &Json) -> Vec<ValidatorKey> {
    arr(j).iter().map(vkey).collect()
}

fn ticket(j: &Json) -> Ticket {
    Ticket {
        id: j.get("id").hash(),
        attempt: j.get("attempt").u64() as u8,
    }
}

fn state(j: &Json) -> SafroleState {
    let eta: Vec<Hash> = arr(j.get("eta")).iter().map(|h| h.hash()).collect();
    let seal_keys = match j.get("gamma_s").variant() {
        ("tickets", t) => SealKeys::Tickets(arr(t).iter().map(ticket).collect()),
        ("keys", k) => SealKeys::Keys(arr(k).iter().map(|h| h.hash()).collect()),
        (v, _) => panic!("gamma_s: {v}"),
    };
    SafroleState {
        tau: j.get("tau").u64() as u32,
        eta: [eta[0], eta[1], eta[2], eta[3]],
        prev: vkeys(j.get("lambda")),
        active: vkeys(j.get("kappa")),
        pending: vkeys(j.get("gamma_k")),
        staging: vkeys(j.get("iota")),
        accumulator: arr(j.get("gamma_a")).iter().map(ticket).collect(),
        seal_keys,
        ring_root: j.get("gamma_z").bytes(),
    }
}

fn input(j: &Json, pre: &Json) -> SafroleInput {
    let mut proof = [0u8; 784];
    SafroleInput {
        slot: j.get("slot").u64() as u32,
        entropy: j.get("entropy").hash(),
        tickets: arr(j.get("extrinsic"))
            .iter()
            .map(|t| {
                proof.copy_from_slice(&t.get("signature").bytes());
                TicketProof {
                    attempt: t.get("attempt").u64() as u8,
                    proof,
                }
            })
            .collect(),
        offenders: arr(pre.get("post_offenders"))
            .iter()
            .map(|h| h.hash())
            .collect(),
    }
}

/// A comparable view of a state.
type View = (
    u32,
    Vec<Hash>,
    [Vec<ValidatorKey>; 4],
    Vec<(Hash, u8)>,
    String,
    Vec<u8>,
);

fn tickets_view(t: &[Ticket]) -> Vec<(Hash, u8)> {
    t.iter().map(|t| (t.id, t.attempt)).collect()
}

fn view(s: &SafroleState) -> View {
    let sk = match &s.seal_keys {
        SealKeys::Tickets(t) => format!("T{:?}", tickets_view(t)),
        SealKeys::Keys(k) => format!("K{k:?}"),
    };
    (
        s.tau,
        s.eta.to_vec(),
        [
            s.prev.clone(),
            s.active.clone(),
            s.pending.clone(),
            s.staging.clone(),
        ],
        tickets_view(&s.accumulator),
        sk,
        s.ring_root.clone(),
    )
}

fn mark_view(m: &Option<EpochMark>) -> Option<(Hash, Hash, Vec<(Hash, Hash)>)> {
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

fn is_ok(j: &Json) -> bool {
    j.get("output").variant().0 == "ok"
}

/// Add one accepted vector's facts to the oracle (jam-lean `Oracle.add`).
fn learn(p: &Params, j: &Json) {
    let pre = state(j.get("pre_state"));
    let post = state(j.get("post_state"));
    let i = input(j.get("input"), j.get("pre_state"));
    let change = pre.tau / p.epoch_len < post.tau / p.epoch_len;
    let new_ids: Vec<Hash> = post
        .accumulator
        .iter()
        .filter(|t| change || !pre.accumulator.iter().any(|a| a.id == t.id))
        .map(|t| t.id)
        .collect();
    ORACLE.with(|o| {
        let mut o = o.borrow_mut();
        if change {
            o.roots.push((
                post.pending.iter().map(key_bs).collect(),
                post.ring_root.clone(),
            ));
        }
        if i.tickets.is_empty() {
            return;
        }
        assert_eq!(
            new_ids.len(),
            i.tickets.len(),
            "new tickets are not all in γ′_A"
        );
        for (x, id) in i.tickets.iter().zip(new_ids) {
            let ctx = jam_safrole::ticket_context(&post.eta[2], x.attempt);
            o.valid
                .push((post.ring_root.clone(), ctx, x.proof.to_vec()));
            o.out.push((x.proof.to_vec(), id));
        }
    });
}

/// GP v0.8.1's null key in the expected γ′_P and H_E (jam-lean `nullTo081`).
fn null_to_081(
    pre: &SafroleState,
    offenders: &[Hash],
    post: &mut SafroleState,
    mark: &mut Option<EpochMark>,
) {
    let nulled = |i: usize| {
        pre.staging
            .get(i)
            .is_some_and(|k| offenders.contains(&key_ed(k)))
    };
    for (i, k) in post.pending.iter_mut().enumerate() {
        if nulled(i) && *k == [0u8; 336] {
            *k = null_key();
        }
    }
    if let Some(m) = mark {
        for (i, v) in m.validators.iter_mut().enumerate() {
            if nulled(i) && v.ed25519 == [0u8; 32] {
                v.ed25519 = key_ed(&null_key());
            }
        }
    }
}

fn expected_mark(j: &Json) -> Option<EpochMark> {
    match j {
        Json::Null => None,
        m => Some(EpochMark {
            entropy: m.get("entropy").hash(),
            tickets_entropy: m.get("tickets_entropy").hash(),
            validators: arr(m.get("validators"))
                .iter()
                .map(|v| jam_codec::ValidatorKeys {
                    bandersnatch: v.get("bandersnatch").hash(),
                    ed25519: v.get("ed25519").hash(),
                })
                .collect(),
        }),
    }
}

#[test]
fn safrole_vectors() {
    let mut n = 0;
    for chain in ["tiny", "full"] {
        let p = params(chain);
        let mut names: Vec<_> = fs::read_dir(stf_dir("safrole", chain))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|x| x.extension().is_some_and(|e| e == "json"))
            .collect();
        names.sort();
        assert!(!names.is_empty(), "{chain}: no vectors");
        let vectors: Vec<Json> = names
            .iter()
            .map(|x| Json::parse(&fs::read_to_string(x).unwrap()).unwrap())
            .collect();
        ORACLE.with(|o| *o.borrow_mut() = Oracle::default());
        for j in vectors.iter().filter(|j| is_ok(j)) {
            learn(&p, j);
        }
        for (path, j) in names.iter().zip(&vectors) {
            let pre = state(j.get("pre_state"));
            let i = input(j.get("input"), j.get("pre_state"));
            let got = safrole::<jam_hash::Blake2b, NoVrf, OracleRing>(
                &OracleRing,
                &p,
                state(j.get("pre_state")),
                &i,
            );
            match (j.get("output").variant(), got) {
                (("ok", ok), Ok((s2, out))) => {
                    let mut post = state(j.get("post_state"));
                    let mut mark = expected_mark(ok.get("epoch_mark"));
                    null_to_081(&pre, &i.offenders, &mut post, &mut mark);
                    assert_eq!(view(&s2), view(&post), "{}: state", path.display());
                    assert_eq!(
                        mark_view(&out.epoch_mark),
                        mark_view(&mark),
                        "{}: H_E",
                        path.display()
                    );
                    let tm = match ok.get("tickets_mark") {
                        Json::Null => None,
                        t => Some(arr(t).iter().map(ticket).collect::<Vec<_>>()),
                    };
                    assert_eq!(
                        out.tickets_mark.as_deref().map(tickets_view),
                        tm.as_deref().map(tickets_view),
                        "{}: H_W",
                        path.display()
                    );
                }
                (("err", e), Err(got)) => assert_eq!(err_name(&got), e.str(), "{}", path.display()),
                ((v, _), Ok(_)) => panic!("{}: expected {v}, got ok", path.display()),
                ((v, _), Err(e)) => {
                    panic!("{}: expected {v}, got {}", path.display(), err_name(&e))
                }
            }
            n += 1;
        }
    }
    assert!(n >= 40, "{n} vectors");
}
