use super::*;

type B = jam_hash::Blake2b;

/// A model VRF: a signature verifies unless its first octet is 0xff; its output is octets 1..33.
struct V;
impl BsVrf for V {
    fn bs_verify(_key: &[u8], _ctx: &[u8], _msg: &[u8], sig: &[u8]) -> bool {
        !sig.is_empty() && sig[0] != 0xff
    }
    fn bs_output(sig: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        h.copy_from_slice(&sig[1..33]);
        h
    }
}

/// A model ring VRF: a proof verifies unless its first octet is 0xff; its output is octets 1..33;
/// the root records the key count and the first key's first octet.
struct R;
impl BsRing for R {
    fn ring_root(&self, keys: &[[u8; 32]]) -> Vec<u8> {
        let mut r = vec![0u8; 144];
        r[0] = keys.len() as u8;
        if !keys.is_empty() {
            r[1] = keys[0][0];
        }
        r
    }
    fn ring_verify(&self, _root: &[u8], _ctx: &[u8], _msg: &[u8], proof: &[u8]) -> bool {
        proof[0] != 0xff
    }
    fn ring_output(&self, proof: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        h.copy_from_slice(&proof[1..33]);
        h
    }
}

const P: Params = Params {
    epoch_len: 12,
    tail_start: 10,
    max_block_tickets: 3,
};

fn vkey(b: u8, e: u8) -> ValidatorKey {
    let mut k = [0u8; 336];
    k[..32].fill(b);
    k[32..64].fill(e);
    k
}

fn keys(base: u8) -> Vec<ValidatorKey> {
    vec![
        vkey(base, base),
        vkey(base + 1, base + 1),
        vkey(base + 2, base + 2),
    ]
}

fn state(tau: u32) -> SafroleState {
    SafroleState {
        tau,
        eta: [[0; 32], [1; 32], [2; 32], [3; 32]],
        prev: keys(10),
        active: keys(20),
        pending: keys(30),
        staging: keys(40),
        accumulator: vec![],
        seal_keys: SealKeys::Keys(vec![[0; 32]; 12]),
        ring_root: vec![9; 144],
    }
}

fn proof(id: u8, attempt: u8) -> TicketProof {
    let mut p = [0u8; 784];
    p[1..33].fill(id);
    TicketProof { attempt, proof: p }
}

fn input(slot: u32, tickets: Vec<TicketProof>) -> SafroleInput {
    SafroleInput {
        slot,
        entropy: [5; 32],
        tickets,
        offenders: vec![],
    }
}

fn ticket(id: u8, attempt: u8) -> Ticket {
    Ticket {
        id: [id; 32],
        attempt,
    }
}

fn ids(ts: &[Ticket]) -> Vec<(u8, u8)> {
    let mut v = vec![];
    for t in ts {
        v.push((t.id[0], t.attempt));
    }
    v
}

fn err(r: Result<(SafroleState, SafroleOutput), SafroleError>) -> SafroleError {
    match r {
        Ok(_) => panic!("expected an error"),
        Err(e) => e,
    }
}

fn ok(r: Result<(SafroleState, SafroleOutput), SafroleError>) -> (SafroleState, SafroleOutput) {
    match r {
        Ok(x) => x,
        Err(_) => panic!("expected success"),
    }
}

#[test]
fn null_key_and_filter() {
    let n = null_key();
    assert_eq!(key_bs(&n), [0; 32]);
    let mut e = [0u8; 32];
    e[0] = 2;
    assert_eq!(key_ed(&n), e);
    let out = offenders_filter(&[[41; 32]], &keys(40));
    assert_eq!(out[0], keys(40)[0]);
    assert_eq!(out[1], n);
    assert_eq!(out[2], keys(40)[2]);
}

#[test]
fn outside_in_orders() {
    let s: Vec<Ticket> = (0..5).map(|i| ticket(i, 0)).collect();
    assert_eq!(
        ids(&outside_in(&s)),
        vec![(0, 0), (4, 0), (1, 0), (3, 0), (2, 0)]
    );
    assert!(outside_in(&[]).is_empty());
    let s: Vec<Ticket> = (0..4).map(|i| ticket(i, 0)).collect();
    assert_eq!(ids(&outside_in(&s)), vec![(0, 0), (3, 0), (1, 0), (2, 0)]);
}

#[test]
fn sort_is_stable_by_id() {
    let s = vec![
        ticket(3, 0),
        ticket(1, 0),
        ticket(3, 1),
        ticket(2, 0),
        ticket(1, 1),
    ];
    let want = vec![(1, 0), (1, 1), (2, 0), (3, 0), (3, 1)];
    assert_eq!(ids(&accumulate(&s, &[], 9)), want);
    for cap in 0..7 {
        let w = want[..cap.min(5)].to_vec();
        assert_eq!(ids(&accumulate(&s, &[], cap)), w);
        assert_eq!(ids(&accumulate(&s[..2], &s[2..], cap)), w);
        assert_eq!(ids(&accumulate(&[], &s, cap)), w);
    }
}

#[test]
fn max_attempts_is_ceiling() {
    assert_eq!(max_attempts(12, 3), 8);
    assert_eq!(max_attempts(12, 5), 5);
    assert_eq!(max_attempts(600, 1023), 2);
    assert_eq!(max_attempts(12, 0), 0);
    assert_eq!(max_attempts(0, 3), 0);
    assert_eq!(max_attempts(1, 2), 1);
    assert_eq!(max_attempts(u32::MAX, 1), 2 * u32::MAX as u64);
    assert_eq!(max_attempts(u32::MAX, usize::MAX), 1);
}

#[test]
fn fallback_keys_pick_by_hash() {
    let k = keys(20);
    let f = fallback_keys::<B>(12, &[7; 32], &k);
    assert_eq!(f.len(), 12);
    for i in 0..12u32 {
        let mut m = vec![7u8; 32];
        m.extend_from_slice(&i.to_le_bytes());
        let h = B::hash256(&m);
        let j = u32::from_le_bytes([h[0], h[1], h[2], h[3]]) as usize % 3;
        assert_eq!(f[i as usize], key_bs(&k[j]));
    }
    // empty key set: the null key's Bandersnatch component
    assert_eq!(fallback_keys::<B>(2, &[7; 32], &[]), vec![[0; 32]; 2]);
}

#[test]
fn same_epoch_without_tickets() {
    let (s, o) = ok(safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![])));
    assert_eq!(s.tau, 2);
    let mut m = vec![0u8; 32];
    m.extend_from_slice(&[5; 32]);
    assert_eq!(s.eta, [B::hash256(&m), [1; 32], [2; 32], [3; 32]]);
    assert_eq!(s.pending, keys(30));
    assert_eq!(s.active, keys(20));
    assert_eq!(s.prev, keys(10));
    assert_eq!(s.ring_root, vec![9; 144]);
    assert!(o.epoch_mark.is_none() && o.tickets_mark.is_none());
}

#[test]
fn epoch_change_rotates_keys_entropy_and_falls_back() {
    let mut i = input(13, vec![]);
    i.offenders = vec![[41; 32]];
    let (s, o) = ok(safrole::<B, V, R>(&R, &P, state(5), &i));
    let p = offenders_filter(&[[41; 32]], &keys(40));
    assert_eq!(s.pending, p);
    assert_eq!(s.active, keys(30));
    assert_eq!(s.prev, keys(20));
    assert_eq!(s.staging, keys(40));
    assert_eq!(s.ring_root, R.ring_root(&bs_keys(&p)));
    assert_eq!(&s.eta[1..], &[[0; 32], [1; 32], [2; 32]]);
    // the accumulator was not full: fallback keys from η'_2 = η_1 over κ' = γ_P
    match s.seal_keys {
        SealKeys::Keys(k) => assert_eq!(k, fallback_keys::<B>(12, &[1; 32], &keys(30))),
        SealKeys::Tickets(_) => panic!("expected fallback keys"),
    }
    let em = o.epoch_mark.unwrap();
    assert_eq!((em.entropy, em.tickets_entropy), ([0; 32], [1; 32]));
    assert_eq!(em.validators.len(), 3);
    assert_eq!(em.validators[1].ed25519, key_ed(&null_key()));
    assert!(o.tickets_mark.is_none());
}

fn full_acc() -> Vec<Ticket> {
    (0..12).map(|i| ticket(10 + i, 0)).collect()
}

#[test]
fn epoch_change_from_tail_with_full_accumulator_uses_tickets() {
    let mut s0 = state(10);
    s0.accumulator = full_acc();
    let (s, _) = ok(safrole::<B, V, R>(&R, &P, s0, &input(12, vec![])));
    match s.seal_keys {
        SealKeys::Tickets(t) => assert_eq!(ids(&t), ids(&outside_in(&full_acc()))),
        SealKeys::Keys(_) => panic!("expected tickets"),
    }
    assert!(s.accumulator.is_empty());
}

#[test]
fn skipped_epoch_falls_back_even_with_full_accumulator() {
    let mut s0 = state(10);
    s0.accumulator = full_acc();
    let (s, _) = ok(safrole::<B, V, R>(&R, &P, s0, &input(24, vec![])));
    assert!(matches!(s.seal_keys, SealKeys::Keys(_)));
}

#[test]
fn epoch_change_before_tail_falls_back() {
    let mut s0 = state(9);
    s0.accumulator = full_acc();
    let (s, _) = ok(safrole::<B, V, R>(&R, &P, s0, &input(12, vec![])));
    assert!(matches!(s.seal_keys, SealKeys::Keys(_)));
}

#[test]
fn tickets_mark_on_crossing_into_tail() {
    let mut s0 = state(9);
    s0.accumulator = full_acc();
    let (_, o) = ok(safrole::<B, V, R>(&R, &P, s0, &input(10, vec![])));
    assert_eq!(ids(&o.tickets_mark.unwrap()), ids(&outside_in(&full_acc())));
    // not full: no mark
    let mut s0 = state(9);
    s0.accumulator = full_acc()[1..].to_vec();
    let (_, o) = ok(safrole::<B, V, R>(&R, &P, s0, &input(10, vec![])));
    assert!(o.tickets_mark.is_none());
    // already in the tail: no mark
    let mut s0 = state(10);
    s0.accumulator = full_acc();
    let (_, o) = ok(safrole::<B, V, R>(&R, &P, s0, &input(11, vec![])));
    assert!(o.tickets_mark.is_none());
}

#[test]
fn tickets_accumulate_sorted_and_truncated() {
    let mut s0 = state(1);
    s0.accumulator = vec![ticket(2, 0), ticket(6, 0)];
    let (s, _) = ok(safrole::<B, V, R>(
        &R,
        &P,
        s0,
        &input(2, vec![proof(1, 0), proof(4, 7)]),
    ));
    assert_eq!(ids(&s.accumulator), vec![(1, 0), (2, 0), (4, 7), (6, 0)]);
    // a full accumulator keeps the lowest identifiers
    let mut s0 = state(1);
    s0.accumulator = full_acc();
    let (s, _) = ok(safrole::<B, V, R>(&R, &P, s0, &input(2, vec![proof(1, 0)])));
    assert_eq!(s.accumulator.len(), 12);
    assert_eq!(ids(&s.accumulator[..2]), vec![(1, 0), (10, 0)]);
}

#[test]
fn new_epoch_drops_the_old_accumulator() {
    let mut s0 = state(5);
    s0.accumulator = vec![ticket(2, 0)];
    let (s, _) = ok(safrole::<B, V, R>(
        &R,
        &P,
        s0,
        &input(13, vec![proof(1, 0)]),
    ));
    assert_eq!(ids(&s.accumulator), vec![(1, 0)]);
}

// Each rejection, alone.
#[test]
fn rejects_bad_slot() {
    assert!(matches!(
        err(safrole::<B, V, R>(&R, &P, state(5), &input(5, vec![]))),
        SafroleError::BadSlot
    ));
    assert!(matches!(
        err(safrole::<B, V, R>(&R, &P, state(5), &input(4, vec![]))),
        SafroleError::BadSlot
    ));
}

#[test]
fn rejects_unexpected_ticket() {
    let r = safrole::<B, V, R>(
        &R,
        &P,
        state(1),
        &input(2, vec![proof(1, 0), proof(2, 0), proof(3, 0), proof(4, 0)]),
    );
    assert!(matches!(err(r), SafroleError::UnexpectedTicket));
    // in the tail, none at all
    let r = safrole::<B, V, R>(&R, &P, state(9), &input(10, vec![proof(1, 0)]));
    assert!(matches!(err(r), SafroleError::UnexpectedTicket));
    // the limit itself is accepted
    ok(safrole::<B, V, R>(
        &R,
        &P,
        state(1),
        &input(2, vec![proof(1, 0), proof(2, 0), proof(3, 0)]),
    ));
}

#[test]
fn rejects_bad_ticket_attempt() {
    // n = ⌈24/3⌉ = 8
    let r = safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![proof(1, 8)]));
    assert!(matches!(err(r), SafroleError::BadTicketAttempt));
    ok(safrole::<B, V, R>(
        &R,
        &P,
        state(1),
        &input(2, vec![proof(1, 7)]),
    ));
}

#[test]
fn rejects_bad_ticket_proof() {
    let mut p = proof(1, 0);
    p.proof[0] = 0xff;
    let r = safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![p]));
    assert!(matches!(err(r), SafroleError::BadTicketProof));
}

#[test]
fn rejects_bad_ticket_order() {
    let r = safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![proof(2, 0), proof(1, 0)]));
    assert!(matches!(err(r), SafroleError::BadTicketOrder));
    let r = safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![proof(1, 0), proof(1, 1)]));
    assert!(matches!(err(r), SafroleError::BadTicketOrder));
}

#[test]
fn rejects_duplicate_ticket() {
    let mut s0 = state(1);
    s0.accumulator = vec![ticket(1, 3)];
    let r = safrole::<B, V, R>(&R, &P, s0, &input(2, vec![proof(1, 0)]));
    assert!(matches!(err(r), SafroleError::DuplicateTicket));
}

#[test]
fn rejects_useless_ticket() {
    let mut s0 = state(1);
    s0.accumulator = full_acc();
    let r = safrole::<B, V, R>(&R, &P, s0, &input(2, vec![proof(30, 0)]));
    assert!(matches!(err(r), SafroleError::UselessTicket));
}

#[test]
fn errors_are_checked_in_order() {
    // attempt before proof
    let mut p = proof(1, 9);
    p.proof[0] = 0xff;
    let r = safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![p]));
    assert!(matches!(err(r), SafroleError::BadTicketAttempt));
    // proof before order
    let mut p = proof(1, 0);
    p.proof[0] = 0xff;
    let r = safrole::<B, V, R>(&R, &P, state(1), &input(2, vec![proof(2, 0), p]));
    assert!(matches!(err(r), SafroleError::BadTicketProof));
}

fn sig(out: u8) -> [u8; 96] {
    let mut s = [0u8; 96];
    s[1..33].fill(out);
    s
}

#[test]
fn seal_valid_tickets() {
    let sk = SealKeys::Tickets(full_acc());
    // slot 13 → index 1 → ticket id 11
    assert!(seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &sig(11),
        &sig(0)
    ));
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &sig(12),
        &sig(0)
    ));
    let mut bad = sig(11);
    bad[0] = 0xff;
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &bad,
        &sig(0)
    ));
    let mut badv = sig(0);
    badv[0] = 0xff;
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &sig(11),
        &badv
    ));
    // index beyond a short ticket list
    let sk = SealKeys::Tickets(vec![ticket(10, 0)]);
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &sig(10),
        &sig(0)
    ));
}

#[test]
fn seal_valid_fallback() {
    let mut k = vec![[0u8; 32]; 12];
    k[1] = [1; 32];
    let sk = SealKeys::Keys(k);
    assert!(seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &sig(0),
        &sig(0)
    ));
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[2; 32],
        13,
        b"hdr",
        &sig(0),
        &sig(0)
    ));
    let mut bad = sig(0);
    bad[0] = 0xff;
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &bad,
        &sig(0)
    ));
    let sk = SealKeys::Keys(vec![[1; 32]]);
    assert!(!seal_valid::<V>(
        &P,
        &sk,
        &[3; 32],
        &[1; 32],
        13,
        b"hdr",
        &sig(0),
        &sig(0)
    ));
}

#[test]
fn ticket_context_layout() {
    let c = ticket_context(&[4; 32], 7);
    assert_eq!(&c[..15], b"jam_ticket_seal");
    assert_eq!(&c[15..47], &[4; 32]);
    assert_eq!(c[47], 7);
    assert_eq!(c.len(), 48);
}
