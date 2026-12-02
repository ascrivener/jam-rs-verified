# jam-block

Block-level functions (GP v0.8.1 §5 and Appendix C), proved equal to jam-lean's definitions in
`lean/Refines/JamBlock/`. The file split with the block-import assembly:

- `src/encode.rs` and `lean/Refines/JamBlock/Encode.lean`: the hashes a block commits to;
- `src/inv.rs` and `lean/Refines/JamBlock/Inv.lean`: the statistics bound check;
- `lean/Spec/BlockImport.lean`, `BlockStats.lean`, `BlockBalance.lean`: facts about jam-lean's
  `importBlockWith` that the assembly uses;
- `src/{lib,state,import,known}.rs` (to come): the state, the chain and `import_block_with`.

## `header_hash`

`header_hash<H: Blake2b256>(h: &Header) -> Hash` is $\mathcal{H}(\mathcal{E}(\mathbf{H}))$: Blake2b-256 of
the full header encoding, seal included. It encodes with jam-codec's proved `Encode for Header`,
then hashes with the parameter.

**`Refines.JamBlock.header_hash_spec`**: for a `Blake2b256` instance with `HashRefines`, and a
header with `hfit`, `header_hash` returns, without panicking, `octets32 r = JAM.Header.hash (header h)`.

**`Refines.JamBlock.header_hash_blake2b`**: the same for the proved `jam_hash::Blake2b`, with no
hash hypothesis.

**Hypotheses.**
- `HashRefines inst.hash256`: discharged for `jam_hash::Blake2b` (`header_hash_blake2b`).
- `hfit : (header h).encode.length ≤ usize::MAX`: a physical bound (memory capacity), **derived from
  the decoder (Adam 2026-11-30: derive first): it holds for every header the Rust decoder accepts,
  `Refines.JamCodec.decode_header_hfit`**, since a decoded header re-encodes to exactly its input's
  length (`decode_header_encode_length`). Per-component limits cannot
  discharge it where the hash is needed. jam-lean v0.8.1's `importBlockWith` (`JAM/BlockImport.lean`
  113–134) hashes the last ancestor (H_P) and computes and checks H_X before any component limit
  (tickets eq. 6.32, disputes eq. 10.2, preimages `xtpreimages` and `maxxtpreimagesdatasize`). The Rust
  `import_block_with` keeps that order, so that it returns the same header error. A block decoded
  canonically from n ≤ usize::MAX octets re-encodes to those octets, which bounds it.

**Spec layer.** `Spec.BlockEncode.header_hash_eq`: `JAM.Header.hash h` is Blake2b-256 of
`h.encode`.

**Bridges.** `Bridge.header` (`header_injective`) and `Bridge.JamCollections.octets32`
(`octets32_injective`).

**What is not proved (`header_hash`).** That a header's `extrinsic_hash` field equals the extrinsic's hash, or its
`parent` the parent's hash: those are checks of `importBlockWith`, in the assembly.

## `extrinsic_hash`

`extrinsic_hash<H: Blake2b256>(x: &Extrinsic) -> Hash` is $\mathbf{H}_X = \mathcal{H}(\mathcal{E}(\mathcal{H}^\#(\mathbf{a})))$
(GP v0.8.1 eq. `extrinsichash`), with
$\mathbf{a} = [\mathcal{E}_T(\mathbf{E}_T), \mathbf{p}, \mathbf{g}, \mathcal{E}_A(\mathbf{E}_A), \mathcal{E}_D(\mathbf{E}_D)]$ as in
jam-lean's `Extrinsic.hashParts`. $\mathcal{E}_T$, $\mathcal{E}_A$ and $\mathcal{E}_D$ use jam-codec's proved
encoders. `preimage_part` writes $\mathbf{p}$ (each preimage's service and the hash of its data), and
`guarantee_part` writes $\mathbf{g}$ (each guarantee with its report replaced by the report's hash).
Each part is hashed into a 160-octet buffer, which is hashed for the result.

**`Refines.JamBlock.extrinsic_hash_spec`**: for a `Blake2b256` instance with `HashRefines`, an extrinsic
with `ExtrinsicSorted`, and `hfit`, `extrinsic_hash` returns, without panicking,
`octets32 r = JAM.Extrinsic.hash (extrinsic x)`. Building blocks: `preimage_part_loop_spec`,
`preimage_part_spec`, `guarantee_part_loop_spec`, `guarantee_part_spec`, `hash_vec_spec`.

**`Refines.JamBlock.extrinsic_hash_blake2b`**: the same for the proved `jam_hash::Blake2b`, with no
hash hypothesis.

**`Refines.JamBlock.decode_extrinsic_hash_blake2b`**: for an extrinsic `x` the Rust decoder accepts
(`decode_extrinsic bs c = ok (some x)`, with `hp : p.coreCount = c` and `hcap : 9 * bs.len ≤ usize::MAX`),
`extrinsic_hash` with the proved Blake2b returns jam-lean's `JAM.Extrinsic.hash` of the bridged
extrinsic. Neither `ExtrinsicSorted` nor `hfit` is assumed: both come from the decoder
(`decode_extrinsic_spec`, `decode_extrinsic_hfit`).

**Hypotheses.**
- `HashRefines inst.hash256`: discharged for `jam_hash::Blake2b` (`extrinsic_hash_blake2b`).
- `ExtrinsicSorted x`: every guaranteed report carries `Bridge.ReportSorted`. This type invariant holds
  for every report built through the API (the `HashSet`/`HashDict` constructors), as for jam-codec's
  guarantee encoder. For a block received from the network it is **established by the decoder**:
  every extrinsic `decode_extrinsic` returns carries it (`Refines.JamCodec.decode_extrinsic_spec`), as
  does every block's extrinsic from `decode_block` (`decode_block_spec`).
- `hfit`: the parts' lengths plus the encoding's length fit in a `usize`. It is a physical bound
  (memory capacity), **derived from the decoder (Adam 2026-11-30: derive first): discharged for every
  extrinsic the Rust decoder accepts from at most `usize::MAX / 9` octets,
  `Refines.JamCodec.decode_extrinsic_hfit`**. It is needed where H_X is computed, before any component
  limit is checked (the ordering reason given under `header_hash`). It bounds every buffer the function
  builds. A bound on the encoding alone would not do: $\mathbf{p}$ replaces a preimage shorter than 32
  octets by its 32-octet hash; but the parts total at most eight times the encoding
  (`Spec.Decode.hashParts_length_le`), and the encoding is exactly the input
  (`decode_extrinsic_encode_length`).

**Spec layer.** `Spec.BlockEncode.extrinsic_hash_eq`, `hashParts_eq`, `pPart`, `gPart`.

**Bridges.** `Bridge.extrinsic` (field by field; `extrinsic_injective_of_sorted`), and through it
`ticketProof`, `preimageItem`, `guarantee`, `assurance` and `disputes`.

**What is not proved (`extrinsic_hash`).** That the header's `extrinsic_hash` field equals it: that is
a check of `importBlockWith`, in the assembly.

**Tests.** Unit tests (`src/tests.rs`): the hash covers the whole encoding, seal included, and
equals Blake2b-256 of the encoding. Difftest tag `header_hash`: random headers (as for jam-codec's
`header` tag), checked against both the generated `header_hash` and jam-lean's `JAM.Header.hash`. Difftest tag `extrinsic`: random
extrinsics (tickets, preimages, guarantees, assurances and disputes), whose encoding and hash are
checked against the generated code and jam-lean's `Extrinsic.encode` / `Extrinsic.hash`. Tag `block`:
a random header and extrinsic, whose `Block::encode` is checked against jam-lean's `Block.encode`.

## `stats_bound_ok` (statistics counters bound)

`stats_bound_ok(vs, vl, tau, E, mt)` checks `Spec.BlockStats.StatsBound`: every π_V record has each
counter at most τ mod E + 1 blocks' worth (`RecBound`: blocks, tickets ≤ `mt` per block, preimages,
octets, guarantees, assurances), and every π_L record at most E + 1 blocks' worth. It works in `u128`,
so the products cannot overflow.

**`Refines.JamBlock.Inv.stats_bound_ok_spec`**: `stats_bound_ok` returns `true` exactly when both
conjuncts hold of the bridged records (`vrec`). No hypotheses. Parts: `recs_bound_ok_loop_spec`,
`recBound_iff`. Tests (`inv.rs`): zero records pass; each counter alone over its bound fails; the π_L
bound and the epoch wrap.

## The chain state (`state.rs`, `Bridge/JamBlockState.lean`)

`State` has one field per component of σ, in the order of jam-lean's `JAM.State`. It is flat: it
does not embed `jam_safrole::SafroleState` or `jam_accumulate::ctx::PartialState`, because both
carry ι (and the partial state φ as well), so embedding them would store a component twice and need
an equality invariant between the copies. Block import builds each transition's input from the
fields.

`Bridge.Block.stateOf` maps each field through the bridge of the crate that owns its type; the
module doc has the full table (all 27 `JAM.State` fields, χ's five as separate rows). Numbers go
through `.val`, so nothing is clamped: every width fact jam-lean's `Nat` fields need is a theorem
about the Rust result, from the component refinement that produced it:

| field | Rust width | why σ′'s value fits |
|---|---|---|
| τ, each β_H entry's slot | `u32` | equal to the header's slot, a decoded `u32` |
| θ's ids; χ_M, χ_V, χ_R, χ_A; χ_Z's ids and gas | `u32` / `u64` | `accumulate_spec_cap` equates the Rust result with jam-lean's, under `StateInv` (`alwaysAccSize`, `BalanceBound`, …) and `BlockAccOK` |
| δ's numeric fields | `u32` / `u64` | `accumulate_spec_cap` and the preimages theorem, under `StateInv`'s `BalanceBound`, `DepositOK`, `FootprintInv` |
| π_V, π_L counters | `u64` | `StatsBound` with `Spec.BlockStats.RecBound.lt_u64` and `ParamsOK.tickets` |
| π_C, π_S records | `u32` / `u64` | the statistics theorem's `CFits`/`SFits` (`coreStats_fits_bridged`) |

`stateOf_injective` holds under `StateInvR`, the order invariants each component bridge needs. It is
the project's one `StateInvR`: the chain-invariant work proves it preserved (R1 = `accounts` +
`alwaysAcc`, R2 = `disputes`, R3 = `rho`, R4 = `recent`, R5 = `ready` + `accumulated`); `serviceStats`
is the statistics stage's.

`ParamsOK` (`Refines/JamBlock/Params.lean`) collects the parameter bounds the component theorems
take, each conjunct naming its theorem: I·C·(E+1) < 2^32 and 0 < I (`accumulate_spec_cap`'s
`hpar`), K < 2^32 (`RecBound.lt_u64`), C·(G_R + W_M + W_X + T + W_I + I) < 2^64 (`serviceLim`,
`serviceStats_fits`'s `hlim`), C < 2^16 (`coreBound`, core indices are `u16`; it gives the lemma `ParamsOK.validators`, 3C < 2^32, so validator-set lengths fit a `u32`), and
2 ≤ C (`cores`, without which 𝕍 is empty), J < 2^32 (`reportDeps`, for the setup's `PrepCap`), and 3C + 257 ≤ 2^16 (`ringFits`: the Bandersnatch ring domain for 3C keys lies in the range 257 ≤ dom ≤ 2^16 that the proved ring instance supports; used by the closed theorems at `cryptoFor srs (ringDomainOf P)`), and (H + E(E+1) + E + 1)·C < 2^64 (`knownLim`: the known work packages of β_H, ξ, ω and ρ fit a 64-bit vector, for `KnownFits`). `paramsOK_full`, `paramsOK_tiny`, `paramsOK_fuzz` by
`decide`. G_T < 2^32 is not a conjunct: no component theorem takes it, and the per-block
`AccGasBound` (g < 2^63, g ≥ G_T) bounds G_T.

## The state root (`serialize.rs`, `Refines/JamBlock/Serialize.lean`, `Refines/JamBlock/StateRoot.lean`)

`serialize_state` builds $T(\sigma)$ (GP §D.1) as a `SortedMap<Key31, Vec<u8>>`: it inserts the
sixteen component encodings C(1)–C(16) under `key_of_index(i)`, in jam-lean's `serializeList` order,
then each account's pairs (`put_accounts`). `state_root` is `dict_root` of it: the Merkle root
$M_\sigma(\sigma) = M(T(\sigma))$ (GP §D.2).

- **`serialize_state_spec`**: under `HashRefines` on the `jam_hash::Blake2b256` instance (the account
  keys' hash and the trie's), `StateInvR s` and `SerialFits s`, `serialize_state` returns, without panicking, a
  dictionary with ascending keys whose bridge `sortedMap key31 bytes` is jam-lean's
  `JAM.State.serialize (stateOf s)`. Inserting in list order equals `ofList` (`ofList_insAll`).
- **`state_root_spec`**: under the same `HashRefines`, `state_root` returns jam-lean's `JAM.State.root (stateOf s)`.
- Witnesses: `state_root_blake2b` (the proved `jam_hash::Blake2b`), `state_root_model`
  (`Bridge.model`), `state_root_empty` (the empty state with every hypothesis discharged).
- `SerialFits` is the physical capacity bound: each component encoding has length ≤ `Usize.max`
  (field `c1`…`c16`), and so does the dictionary's entry count, 16 + Σ (1 + |entries| + |preimages|).
  `serialFits_of_lt` gives it when the total is below 2^32; Aeneas keeps `usize`'s width abstract, so
  a 64-bit bound is not available. It is a named hypothesis for now. Adam (2026-11-30) asked for it to be derived first; most of it
  does not derive from today's invariants (README's preconditions row gives the reason per component:
  missing length invariants on the `Vec` components, bounds only in τ for β_B and ψ, which at τ < 2^32
  exceed a 2^32 − 1 address space, or no invariant at all). Pieces are derived as the length
  invariants land. The belt's encoding uses `encode_mmr_fit_spec`, an exact-fit
  version of jam-history's `encode_mmr_spec` (whose bound has slack 9 + 33·|β_B| that `SerialFits`
  does not give).
- jam-lean is reached only through `Spec.StateSerialize` (`serializeList_eq`, `serialize_eq`, `root_eq`,
  `gamma_eq`, `serviceRecord_eq`, and the component restatements). No new bridges.
- **Not proved:** that block import calls `state_root` (the block-import wrapper's theorem); anything
  about efficiency.

## Facts about jam-lean's block import (Spec layer)

- **`Spec.BlockImport.throughGuarantees_stages`**: the prefix `throughGuarantees` (everything before
  accumulation) equals its six stages in sequence: `headerStage`, `disputesStage`, `safroleStage`,
  `sealStage`, `assurancesStage`, `guaranteesStage`. The Rust assembly follows these stages one by one.
- **`Spec.BlockStats.statsBound_preserved`**: a successful `importBlockWith` keeps `StatsBound`
  (from `validatorStats_bound`; each block adds at most one block's worth to π_V, and an epoch change
  moves π_V to π_L). Genesis: `statsBound_of_zero`. `RecBound.lt_u64` gives the `u64` widths of the
  Rust records.
- **`Spec.BlockBalance.importBlockWith_balEq`**: σ′'s accounts have the same keys and balances as the
  accounts of some successful accumulation from σ's partial state at slot H_T. Preimage integration
  changes no balance (`integrate_balEq`, `preimages_balEq`). This statement does not name which η′₀
  and 𝐑 accumulation sees; the assembly's refined version does.

**Not proved here:** any Rust import function. These are the pieces the assembly
(`import_block_with_spec`) composes.
