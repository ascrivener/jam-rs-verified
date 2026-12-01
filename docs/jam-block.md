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
