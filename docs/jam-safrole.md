# jam-safrole: the Safrole transition and the seal check (GP v0.8.1 §6)

`crates/jam-safrole` implements jam-lean's `JAM.safrole` and `JAM.sealValid` (`JAM/Safrole.lean`):
key rotation with the offenders filter Φ and the new ring root γ′_Z, the entropy η′, the
slot-sealer sequence γ′_S (outside-in sequencer Z, fallback F), the markers H_E and H_W, the tickets
extrinsic E_T and the accumulator γ′_A; and the header's seal and entropy-source conditions.

## Shape

- **Types.**
  - In jam-codec, next to the other block types: `Ticket`, `TicketProof`, `ValidatorKeys`,
    `EpochMark`, `ValidatorKey = [u8; 336]`.
    - `Ticket`, `ValidatorKeys` and `EpochMark` are to be replaced by the header codec's identical
      definitions when that PR lands; `TicketProof` stays here.
  - In jam-safrole: `SealKeys`, `SafroleState`, `SafroleInput`, `SafroleOutput`, `SafroleError`
    (jam-lean's seven names) and `Params` (E, Y, K).
- **Crypto is a parameter.**
  - Blake2b-256 comes through jam-hash's `Blake2b256`. The proved `jam_hash::Blake2b` discharges
    `HashRefines` by theorem (`safrole_blake2b`); the tests and the difftest use it.
  - The Thin VRF (`bs_verify`, `bs_output`) comes through the trait `BsVrf`.
  - The ring VRF (`ring_root`, `ring_verify`, `ring_output`) comes through the trait `BsRing`, whose
    methods take `&self`: `safrole` receives the instance value `ring`, which holds what the
    primitives need (the crypto child's instance holds the parsed SRS).
  - `ring_root` returns a `Vec<u8>` because jam-lean's O returns `[]` for an undersized SRS. With
    a fixed 144-octet return, the hypothesis would be unsatisfiable for such a crypto parameter.
- **Order of checks.** jam-lean's order:
  1. the timeslot;
  2. |E_T| against K (0 in the tail);
  3. every entry index against n = ⌈2E/|γ′_P|⌉;
  4. every ring proof;
  5. the order of **n**;
  6. disjointness from γ_A;
  7. **n** ⊆ γ′_A.
- **n without overflow.** n is computed as (2E − 1)/|γ′_P| + 1, and 0 when either is 0, as jam-lean's
  natural division gives.
- **γ′_A.**
  - The tickets of **n** ++ base are inserted one at a time, from the end, into a sorted vector
    capped at E entries. Each goes before the first ticket it is not above.
  - This is jam-lean's stable `mergeSort` followed by `take E` (`mergeSort_cons_ins`,
    `take_ins_take`), but no vector ever exceeds E entries. So no capacity hypothesis on γ_A is
    needed.
- **seal_valid** takes the header's unsigned encoding as an argument, so it does not depend on the
  header codec. The theorem relates it to any `JAM.Header` whose `encodeUnsigned` is those octets.

## Theorems (`lean/Refines/JamSafrole/`)

**`safrole_spec`** is the main theorem.
- **What it proves:** `safrole` returns, without panicking, `JAM.safrole params c` of the bridged
  state and input: the same error, or the same posterior state and markers.
- **Hypotheses:**
  - `ParamsAgree params p`: the three constants are those of `params`;
  - `HashRefines` (Blake2b);
  - `BsRingRefines rinst ring c`: the ring instance value returns `c`'s ring root, verification and output on
    the same octets. Verification is required only for a context and message with 300 octets to
    spare below `usize::MAX`; the ticket proofs (48-octet context, empty message) discharge this.
  - No state invariant: η is an array of four, and jam-lean's `getD` agrees.
- **Bridges** (`lean/Bridge/JamSafrole.lean`):
  - `state`, `input`, `output`, `error`, `result` and `sealKeys`, field by field, each proved
    injective;
  - jam-codec's `ticket`, `ticketProof`, `validatorKeys` and `epochMark`.
- **Does not prove:**
  - the ring VRF, which is a hypothesis. Blake2b is a hypothesis of `safrole_spec`, discharged in
    `safrole_blake2b` by jam-hash's proved instance;
  - that the offenders are ψ′_O, or that the entropy input is 𝒴(H_V). Both are block-import
    assembly.

**`seal_valid_spec`**.
- **What it proves:** `seal_valid` equals `JAM.sealValid params c` of the bridged γ′_S, η′_3 and
  author key, for every header with that timeslot, unsigned encoding, seal and VRF signature.
- **Hypotheses:**
  - `BsVrfRefines vinst c`, whose verification is guarded on the context and message having 300 octets to
    spare below `usize::MAX`. The contexts (at most 49 octets) and the entropy VRF's empty message
    discharge the guard;
  - `hlen : unsigned.length + 300 ≤ Usize.max`, a physical capacity bound for the seal's message.
- **Does not prove:**
  - the Thin VRF, which is a hypothesis;
  - that the author key is κ′ at H_I.

**Witnesses.**
- `safrole_blake2b` applies `safrole_spec` at jam-hash's proved `Blake2b`, leaving only the ring
  hypothesis and `ParamsAgree`.
- `safrole_model` and `seal_valid_model` apply the theorems to model instances computing `c`'s own
  primitives (`Bridge.modelVrf`, `Bridge.modelRing`). They hold for every `c` of the right shape
  (`BsShape`: 32-octet outputs), and `shapeWitness_shape` exhibits one.
- The model ring instance shows the hypothesis satisfiable; it is not a ring implementation. The
  crypto child's proved Rust ring VRF will replace it. Its `thin::output` already proves
  `bsRingOut` (`Thin.vrfOutput`).

**Proved instances** (`src/instances.rs`, `lean/Refines/JamSafrole/Instances.lean`).
- `Vrf<H>` is the proved Thin VRF (jam-bandersnatch). `Ring<H, K>` is the proved ring VRF
  (jam-ring) over a parsed SRS and a ring domain `dom`; its ring size is `keyset_size(dom)`.
- `vrf_refines` and `ring_refines` close `BsVrfRefines` / `BsRingRefines` at jam-lean's
  `JAM.cryptoFor s dom`, through `Spec.Instances` (field lemmas by `rfl`). The ring instance needs
  `DomOK dom` (`257 ≤ dom ≤ 2^16`). The chain's domain is jam-lean's `JAM.ringDomainOf p = domainSize (3 · C)`;
  `Spec.Instances.domainSize_bounds` gives `DomOK` for it when `3 · C + 257 ≤ 2^16`
  (tiny, fuzz and full: `domainSize_bounds_tiny`, `_fuzz`, `_full`).
- `safrole_real`, `seal_valid_real`, their `_model` and `_proved` versions, and the `_crypto`
  corollaries at `JAM.crypto s` (`dom = 2048`).
- Tested in `tests/instances.rs` against the Draft 35 ring vectors at two domains: 2048 (ring size
  1791) and 512 (ring size 255).

**Building blocks:**
- keys `key_bs_spec`, `key_ed_spec`, `null_key_spec`;
- hashes `hash_eq_spec`, `hash_lt_spec` (= `octetLt`), `contains_hash_spec`;
- Φ `offenders_filter_spec`, `bs_keys_spec`, `epoch_keys_spec`;
- `ticket_context_spec`, `hash2_spec`;
- `strictly_ordered_spec`, `has_id_spec`, `any_duplicate_spec`, `all_kept_spec`;
- `insert_pos_spec`, `insert_capped_spec`, `accumulate_spec`;
- Z `outside_in_spec`, F `fallback_keys_spec`, n `max_attempts_spec`;
- `bad_attempt_spec`, `bad_proof_spec`, `new_tickets_spec`.

**Spec layer.** `lean/Spec/Safrole.lean` contains:
- `safrole_eq`: the transition as a chain of checks, then named posterior parts;
- `mergeSort_cons_ins` and `take_ins_take`;
- the characterisations `offendersFilter_eq`, `null_eq`, `fallbackKeys_eq`, `decodeLE_four`,
  `encodeLE_four`, `maxAttempts_eq`, `Xticket_eq`, `Xfallback_eq`, `Xentropy_eq`, `outsideIn_eq_filterMap`
  and `sealValid_eq`.

## Tests

`src/tests.rs` uses model crypto. It includes:
- one test per error that only that check catches;
- the check order;
- rotation with Φ, entropy, and the fallback and ticket seal keys (including a skipped epoch);
- H_W at the tail crossing;
- stable sorting with every cap;
- n's edge cases;
- the seal check in both modes.

The difftest (`saf`, `sealv`) runs the extracted Lean, with a toy crypto identical on both sides,
through the model instances.

The davxy `stf/safrole` vectors (tag v0.8.0, pinned as in jam-lean; `crates/jam-vectors/tests/safrole.rs`)
run `safrole` on every tiny and full case. Each run checks the output (H_E and H_W, or the error by
name) and the whole posterior state; on an error, the state must be unchanged.
- Blake2b is jam-hash's proved `Blake2b`.
- The ring VRF is a closed-world oracle built from each chain's vectors, as in jam-lean's model run:
  - 𝒪 maps γ′_P's Bandersnatch keys to γ′_Z for each epoch-changing success case;
  - verification is true exactly on the accepted tickets' (γ′_Z, `$jam_ticket_seal` ⌢ η′_2 ⌢ attempt,
    proof) triples;
  - 𝒴 maps each accepted proof to its identifier in γ′_A.

  The oracle's root keys and contexts are written out in the test, not taken from the code under test.
- So the vectors check everything in §6 except the Bandersnatch arithmetic, including that the Rust
  asks the ring the right questions.
- One edit follows GP v0.8.1's null key (#543), as jam-lean's `nullTo081` does. It applies only in
  `enact-epoch-change-with-padding-1`, and the test asserts that.

The proved ring instance (`instances::Ring`) is not used on these vectors. They were made with the
GP v0.8.0 ring VRF, and under the v0.8.1 instance none of their ticket proofs verifies and no epoch
change's γ′_Z matches. davxy publishes no v0.8.1 Safrole vectors yet; the v0.8.1 ring is checked by
the Draft 35 ring vectors in `tests/instances.rs`.
