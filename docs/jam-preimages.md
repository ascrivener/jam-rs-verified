# jam-preimages: preimage integration (GP v0.8.1 §12.4)

`crates/jam-preimages` implements jam-lean's `JAM.preimages` (`JAM/Preimages.lean`). It checks the
preimages extrinsic $\mathbf{E}_P$ against the prior accounts $\delta$, then integrates it into the
accounts $\delta^\ddagger$ after accumulation at timeslot $\tau'$.

## Shape

- **Types.**
  - The extrinsic pair `Preimage {requester: u32, blob: Vec<u8>}` lives in jam-codec, with the other
    extrinsic types.
  - Accounts are jam-account's `Accounts` (`SortedMap<u32, ServiceAccount>`).
  - `PreimageError` uses jam-lean's names (the vectors').
- **The hash $\mathcal{H}$** (Blake2b-256) is a parameter: jam-shuffle's `Hasher`.
- **Order of checks.** Exactly jam-lean's:
  1. $|\mathbf{E}_P| > 256$ → `TooMany`;
  2. $\sum |\mathbf{i}| > 2^{25}$ → `TooMuchData`. The sum is computed without overflow: each length
     is compared with the room left.
  3. not strictly ascending (by service, then the data lexicographically) → `NotSortedUnique`;
  4. some pair not providable in $\delta$ → `Unneeded`. Providable means the account exists and its
     request for $(\mathcal{H}(\mathbf{i}), |\mathbf{i}|)$ is `[]`, through jam-account's proved
     `request_get`.
- **Integration $I$.** The pairs are integrated in $\mathbf{E}_P$'s order, which is sorted, so it is
  the order of jam-lean's `ExtTreeSet.ofList`. For each pair whose request in the current accounts is
  still `[]`:
  - `request_set(h, |i|, [τ′])`;
  - the preimage is inserted;
  - the account is written back through jam-collections' `SortedMap::get_mut` (from #119).

  The request key already exists, so the footprint is unchanged and `request_set` always succeeds;
  the proof shows this.

## Theorems (`lean/Refines/JamPreimages.lean`)

**`preimages_spec`** is the main theorem.
- **What it proves:**
  - The Rust `preimages` returns, without panicking, `JAM.preimages` of the bridged inputs: the same
    error, or the same accounts (through jam-account's `accountsOf`).
  - On success, the accounts satisfy `AccountsInv`.
- **Hypotheses:**
  - `HashRefines` (Blake2b);
  - `AccountsInv` of $\delta$ and $\delta^\ddagger$: jam-account's type invariant, established by its API;
  - `Cap post 256`: every account in $\delta^\ddagger$ has fewer than `usize::MAX` request entries and
    room for 256 more preimages. This is a physical capacity bound, of the same kind as the disputes
    state's `StateCap`.
- **Bridges:** jam-codec's `preimage`; `preimageError` and `preimagesResult` (injective under
  `AccountsInv`); jam-account's `accountsOf`.
- **Does not prove:**
  - that the second argument really is $\delta^\ddagger$ (block-import assembly);
  - Blake2b, which is a hypothesis.

**`preimages_model`** applies `preimages_spec` at jam-lean's Blake2b (`Bridge.model`).
`empty_inv` shows that the empty accounts dictionary satisfies `AccountsInv` and `Cap _ 256`.

**Building blocks:**
- `bytes_lt_spec`, `preimage_lt_spec`, `ordered_spec`;
- `data_fits_spec`;
- `request_empty_spec`, `providable_spec`, `all_providable_loop_spec`;
- `integrate_one_spec` (one step of $I$, = `Spec.Preimages.integStep`);
- `preimages_loop_spec`.

**Spec layer.** `lean/Spec/Preimages.lean` restates jam-lean:
- `preimages_eq`: the checks in order, then $I$ as a fold over $\mathbf{E}_P$;
- `preimageLt_iff`, `preimagesOrdered_pairwise`, `toList_ofList_of_sorted`;
- `providable_eq`.

## Tests

- `src/tests.rs`, with the `blake2` crate as the hash:
  - each rejection path on its own (`each_error_alone`), including the bounds at exactly 256 pairs
    and $2^{25}$ octets;
  - integration;
  - that integration reads the post-accumulation state;
  - the pair order.
- The difftest (`crates/jam-difftest/src/preimages.rs`, `lean/DiffTest/JamPreimages.lean`) builds the
  accounts from request lists on both sides. `TooMuchData` needs 32 MB of data, so the difftest does
  not reach it; the unit test does.
