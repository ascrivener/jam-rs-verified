# jam-account: service accounts (GP v0.8.1 §9)

The first layer of block-import item 2 (accumulation and its host calls): the service account
$\mathbb{A}$ as jam-lean's `JAM.ServiceAccount` holds it, with its storage, request and preimage
accessors. Later layers (the host functions, $\Psi_A$, the accumulation STF) build on it. Other
state transitions that read $\delta$ (preimages, reports, statistics) can use it too.

| Rust (`crates/jam-account`) | jam-lean (`JAM/Account.lean`) | Theorem (`lean/Refines/JamAccount.lean`, namespace `Refines.JamAccount`) |
|---|---|---|
| `Key27` order (`impl Key`) | `compare` on `List UInt8` | `key27_keyRefines` |
| `state_key_hash` | `stateKeyHash` (first 27 octets of $\mathcal{H}$) | `state_key_hash_spec` |
| `storage_key` | `storageKey` ($C(s, \mathcal{E}_4(2^{32}-1) \frown \mathbf{k})$) | `storage_key_spec` |
| `request_key` | `requestKey` ($C(s, \mathcal{E}_4(z) \frown h)$) | `request_key_spec` |
| `encode_slots`, `decode_slots` | `encodeSlots`, `decodeSlots` | `encode_slots_spec`, `decode_slots_spec` |
| `write_footprint` | $a_i$, $a_o$ of `storageWrite`, or "does not fit" | `write_footprint_spec` (+ `writeRes_eq`) |
| `request_footprint` | $a_i$, $a_o$ of `requestSet`, or "does not fit" | `request_footprint_spec` |
| `threshold`, `ServiceAccount::min_balance` | `minBalance` ($a_t$) | `threshold_spec`, `min_balance_spec` |
| `ServiceAccount::storage_get` | `storageGet` | `storage_get_spec` |
| `ServiceAccount::storage_write_counts`, `storage_commit`, `storage_write` | `storageWrite` | `storage_write_counts_spec`, `storage_commit_spec`, `storage_write_spec` (witness `storage_write_model`) |
| `ServiceAccount::request_get` | `requestGet` | `request_get_spec` |
| `ServiceAccount::request_set_counts`, `request_commit`, `request_set` | `requestSet` | `request_set_counts_spec`, `request_commit_spec`, `request_set_spec` (witness `request_set_model`) |
| `ServiceAccount::request_erase` | `requestErase` | `request_erase_spec` |
| `available_at` | `availableAt` ($I(\mathbf{l}, t)$) | `available_at_spec` |
| `ServiceAccount::historical_lookup` | `historicalLookup` ($\Lambda$) | `historical_lookup_spec` (witness `historical_lookup_model`) |
| `effective_supervisor` | `effectiveSupervisor` | `effective_supervisor_spec` |

Each theorem says the function returns without panicking and equals jam-lean's, read through the
bridges below. Each operation that changes an account also returns `AcctInv` of the result.

**Representation (as jam-lean, its notes v0.8.1-A40–A43).** Storage $\mathbf{s}$ and requests
$\mathbf{l}$ share one dictionary `entries`. It is keyed by the 27 octets of $\mathcal{H}$ that the
state key $C(s, \mathbf{x})$ keeps. $a_i$ and $a_o$ are carried as fields, and each accessor
updates them by its change to GP eq. `deposits`. The Rust uses the same representation, so the
theorems need no assumption about collisions of $C$. That assumption is the paper's, and jam-lean
inherits it.

**Bridges** (`lean/Bridge/JamAccount.lean`, all logic-free, each proved injective):
- `key27`: a `[u8; 27]` as `List UInt8` (`key27_injective`);
- `slotsOf`: a request history `Vec<u32>` as `List Nat` (`slotsOf_injective`);
- `accountOf`: an account field by field. The two dictionaries are read through
  `Bridge.JamCollections.sortedMap` (CLAUDE.md's ofList exception), integers as their values and the
  code hash as its octets. It is injective on accounts satisfying `AcctInv`, i.e. both dictionaries
  strictly ascending (`accountOf_injective`);
- `accountsOf`: the accounts dictionary $\mathbf{d}$ (`sortedMap u32Nat accountOf`). It is injective
  under `AccountsInv`: ascending ids and every account's `AcctInv` (`accountsOf_injective`).

**Field widths.** Ids, timeslots, $a_i$ and the supervisor fields are `u32`. Balances, gas limits,
$a_o$ and $f$ are `u64`. jam-lean's fields are unbounded `Nat`s (its note A44). A bridge from a
narrower type loses nothing; where jam-lean can exceed the Rust width, the layer above handles it:
- **Footprint.** `storage_write`, `request_set` (and the `*_counts` functions) return "does not fit"
  instead of an account when jam-lean's result has $a_i \ge 2^{32}$ or $a_o \ge 2^{64}$. The theorem
  says exactly that, and the account is unchanged. These are cases where $\Omega_W$ and $\Omega_S$
  answer FULL (jam-lean's `overFull`), so the host-call layer equals jam-lean there too.
- **Threshold.** $a_t$ can exceed $2^{64}$ in jam-lean (when $a_o$ is near $2^{64}$), so `threshold`
  computes it in `u128` (D3, approved 2026-11-29; binary-friendly allows `u128` where GP needs it).
- **Balances.** Credits are in the host functions (next layers), under the hypothesis `BalanceBound`
  (D2). Nothing in this crate adds to a balance.

**Hypotheses.**
- `HashRefines inst.hash256` on the `jam_hash::Blake2b256` trait: the instance computes Blake2b-256.
  It is discharged for the proved `jam_hash::Blake2b` (`storage_write_blake2b`,
  `request_set_blake2b`, `historical_lookup_blake2b`), and the `*_model` witnesses apply the
  theorems to `Bridge.model`.
- `AcctInv a` / `MapInv u32Nat d` (type invariants). The `SortedMap` API establishes them, and
  every operation here preserves them (each theorem's conclusion).
- Physical size bounds, as jam-collections' `hcap`:
  - `hk : k.len + 4 ≤ usize::MAX` on storage keys;
  - `ht : 9 + 4·t.len ≤ usize::MAX` on request histories (at most 3 entries in every call);
  - `hcap : entries.len < usize::MAX`.

  At the host-call level, keys come from PVM memory (at most $2^{32}$ octets), so `h64` discharges
  `hk` and `ht`.

**What is not proved.** The carried $a_i$, $a_o$ equal GP eq. `deposits`' sums of $\mathbf{s}$ and
$\mathbf{l}$; this is not a theorem in jam-lean either (A43). Nothing about the hash beyond the
hypothesis. Accounts are not yet removed or cloned: removal needs `SortedMap::remove` with a `Clone`
value type, raised with @parent for the eject layer.

**Tests.** `cargo test -p jam-account` (27 tests) includes a test for each rejection path alone:
- `decode_slots`: empty, count/length mismatch, other lengths;
- each "does not fit" of `write_footprint` and `request_footprint`;
- `request_get` outside $\preimagelen$, and on an undecodable value;
- `historical_lookup` with no preimage, no request, and an unavailable request;
- each case of `effective_supervisor` and `available_at`.

The difftest module (`crates/jam-difftest/src/account.rs`, `lean/DiffTest/JamAccount.lean`) runs
the pure functions on boundary and random inputs, and random operation sequences on an account,
some starting near the footprint bounds.

No JAM implementation other than jam-lean was consulted.
