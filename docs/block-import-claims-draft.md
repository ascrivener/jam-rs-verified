# Block import: draft claims, hypotheses and README rows (for review)

Status: **draft** for the parent, the audit child and Adam. The final text goes into README.md,
docs/jam-block.md and the assembly PR's Claims section. Names marked *(planned)* do not exist yet. The
rest is on `claude/block-import-fn` or main.

## The headline theorems

Each theorem says: **for every chain state and block meeting the hypotheses below, the Rust
`import_block` returns, without panicking, exactly what jam-lean's model of the Gray Paper v0.8.1
(`JAM.importBlockWith`) returns.** On success that is the same new state σ′ and the same import
trace. On failure it is the same block error.

**Scope: one block.** The theorems cover one block imported from a state satisfying the chain
invariant (`StateInv`) and the Rust representation invariant (`StateInvR`). On success the
wrapper theorems prove σ′ keeps `StateInvR`; `Refines.JamBlock.Discharge.stateInv_preserved_of` (core
child) keeps `StateInv`. The chain theorems (core child, README's chain row; headline
`Refines.JamBlock.ChainWrapper.import_chain_spec_interp`, over the wrapper) fold these over a list of
blocks. **The chain loop is a Lean model of a caller, not Rust**: `Chain.runChain` is written by hand in
Lean and the crate has no chain function. The chain theorems say that a caller which threads the state,
appends each imported header and stops at the first error, as `runChain` does, gets jam-lean's fold of its `importBlockWith`
(`JAM.importChainWith`, `JAM/BlockImport.lean`);
the caller itself is unverified.

**The returned trace.** `importTrace` is injective only on traces whose reports are `ReportSorted`.
`Refines.JamBlock.TraceSorted.import_block_trace_sorted` proves the trace `import_block` returns on
`Ok` has that property, and `import_block_lift_injective` that the headline's lift map
`(stateOf, importTrace)` is injective on the result among invariant-carrying values, both under exactly
the headline's 14 hypotheses (audit M5).

| Theorem | Ψ_M (running service code) | Crypto | Lean project | Trusts, beyond the common base |
|---|---|---|---|---|
| **`Refines.JamBlock.Wrapper.import_block_spec_interp`** (headline) | the PVM **interpreter** (`jam-pvm`), proved | the proved instances (below) | `lean/` | nothing extra |
| `Recomp.Arm64.import_block_wrapper_spec` (core child) | the **ARM64 recompiler** (`jam-recomp-rt`), proved | the proved instances | `lean-isa/` (LNSym) | the **LNSym ARM64 model**, and `hrt : NativeRuntime'` (H6, the trusted native runtime contract) |
| `Refines.JamBlock.Wrapper.import_block_spec_pvm` | any `Invoke`/`Mem` instance meeting `InvokeRefinesInv`/`MemOK` | the proved instances | `lean/` | (a building block for the two above) |
| `Refines.JamBlock.Closed.import_block_spec_pvm`/`_interp` (and `_inv`); `Recomp.Arm64.import_block_spec` | as above | the proved instances | `lean/`, `lean-isa/` | intermediate layer: `import_block_with`, with the state root, H_X and the ring domain as inputs (`hroot`, `hxh`, `hd`) |
| `Refines.JamBlock.Discharge.import_block_with_spec` (and `_inv`) | parameter | parameters (`HashRefines`, `EdVerifyRefines`, `BsRingRefines`, `BsVrfRefines`, `KeccakRefines`) | `lean/` | (the parametric core) |

The wrapper theorems also prove that on success σ′ keeps `StateInvR` (their second conjunct).

The crypto is fixed to `JAM.cryptoFor srs (ringDomainOf P)`: jam-lean's GP v0.8.1 primitives (with its
`.vectors` reading of the ring-VRF draft and ZIP-215), with the ring domain `JAM.ringDomainOf P = domainSize
(3·C)`, jam-lean's (`JAM/Model.lean`, reading v0.8.1-A5; 3C is V for the full, tiny and fuzz chains): 512 for tiny and fuzz,
2048 for full, where it is jam-lean's closed model `JAM.crypto srs` (`cryptoFor_full`). The `import_block` wrapper computes the domain itself
(`jam_ring::root::domain_size(3C)`); `Refines.JamBlock.Closed.ring_domain_spec` proves the result is
`ringDomainOf P` for **every** parameter set with `ParamsOK` (through `ringFits`, 3C + 257 ≤ 2^16, inside
`domain_size_spec`'s range), not only at full or tiny. So the caller supplies no domain. The crypto
instances and their theorems:

- Blake2b-256: `blake2b_hashRefines`;
- Keccak-256: `keccak_keccakRefines`;
- Ed25519 (ZIP-215, over the proved SHA-512): `zip215_edVerifyRefines_sha512`;
- Bandersnatch Thin VRF: `vrf_refines_proved`;
- Bandersnatch ring VRF: `ring_refines_proved` (#191).

These theorems have no hypotheses, except the ring VRF, which needs `SrsRepr` and the domain range.

**Common trusted base** (README "Trusted base"): rustc/LLVM, Charon, Aeneas and its standard-library
models, Lean's kernel, and jam-lean as a faithful model of the Gray Paper v0.8.1, including its readings
of the cryptography and of the ring size (`JAM.ringDomainOf`); the statements use only jam-lean's
definitions (`JAM.ringDomainOf` and, for the chain, `JAM.importChainWith` are jam-lean's since pin
`8a129dc`). Every theorem passes
`#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`.

The announcement leads with the interpreter headline, which trusts neither LNSym nor the native
runtime contract.

## Hypotheses of the headline (final form) and how each is discharged

Categories:
- **assumed of the start state, preservation proved**: a property of the chain state assumed of the
  state the theorem starts from (not proved for a real genesis or loaded state) and proved kept by
  each block;
- **type invariant**: established by the Rust type's checked constructor or decoder;
- **parameter fact**: a decidable fact about the protocol parameters, checked by `decide` for full,
  tiny and fuzz;
- **physical**: a size fits a machine word (`usize::MAX`); no real input comes near the bound. This is
  not "fits in available memory": a node runs out of memory long before (see What is not proved);
- **trusted input**: a fact about external data;
- **assumed**: a per-block condition we neither prove nor check inside the theorem;
- **definitional**: it names which jam-lean object the theorem talks about.

| Hypothesis | Plain meaning | Category | Discharge / status |
|---|---|---|---|
| `hI : StateInv P σ` | the chain state satisfies the chain invariant S1–S5, S4a, S4b, S6a, R-c and L1–L8: bounded ρ, ψ, β, ready queue and its dependencies, ξ, total balance (< 2^64), statistics, \|χ_Z\|, validator-set and other lengths | assumed of the start state, preservation proved | satisfiable (`Spec.StateInv.stateInv_minimal`, a synthetic minimal state); not proved for a real genesis or loaded state (#204 ran the decidable checker on the v0.8.1 traces' 2008 states: testing); checkable (`checkStateInv_iff`); kept by a block jam-lean accepts, given `0 < E` and the block's `BlockAccOK`: `Spec.StateInv.stateInv_preserved`, at the Rust level `Refines.JamBlock.Discharge.stateInv_preserved_of`; the block headline exports `StateInvR` only, the chain theorems carry `StateInv` |
| `hs : Bridge.Block.StateInvR s` | the Rust state's sorted collections really are sorted (representation invariant) | type invariant | each field by its type's checked constructor (`from_sorted`); kept by a block: **proved** (the wrapper theorems' second conjunct) |
| `hsort : BlockSorted b` | each guaranteed report's sets are sorted | type invariant | **discharged for a decoded block**: in `Refines.JamBlock.Decoded.import_block_spec_decoded` it is not a hypothesis (`decode_block_sorted`, from `decode_block_spec`); it remains a hypothesis of `import_block_spec_interp`, which takes any Rust block |
| `hgfit` (each guarantee) | each guaranteed report's encoding fits a `usize` (`GuaranteeOk`'s size part; its `ReportSorted` part is `hsort`) | physical | **accepted as physical (Adam, 2026-12-01)**; **discharged for a decoded block**, with no capacity hypothesis, in `Refines.JamBlock.Decoded.import_block_spec_decoded` (`decode_block_hgfit`: each report's encoding is part of the input) |
| `hP : ParamsOK P` | 9 parameter bounds: I·C·(E+1) < 2^32, 0 < I, K < 2^32, C·(G_R+W_M+W_X+T+W_I+I) < 2^64, C < 2^16, 2 ≤ C, J < 2^32, 3C+257 ≤ 2^16, (H+E(E+1)+E+1)·C < 2^64 | parameter fact | `paramsOK_full`, `paramsOK_tiny`, `paramsOK_fuzz` (by `decide`) |
| `h64 : 2^32 < usize::MAX` | the target is 64-bit | physical (target) | **accepted as a stated platform assumption (Adam, 2026-12-01)**; enforced by the compiler (`compile_error!` unless `target_pointer_width = "64"`, in `jam-collections`, `jam-hash` and `jam-block`) |
| `hfit`, `hu`, `hxparts` | the encodings of the retained headers, the unsigned header (+300), and the extrinsic's hash parts plus its encoding, fit a `usize` (`hxparts` implies the former `hxfit`, now derived) | physical | not derivable from jam-lean (it has no total block-size limit). **For a decoded block**, `Refines.JamBlock.Decoded.import_block_spec_decoded` replaces `hxparts`, `hu` and the block's own header `hfit` by one physical bound on the received octets, `hcap : 9·|bs| ≤ usize::MAX` (`decode_block_hfit`, `decode_block_hu`), shared with `extrinsic_hash_spec`'s `hfit` (#182, `decode_extrinsic_hfit`). The retained headers' `hfit` stays as `hfitA` until a chain-level corollary (ancestors were themselves decoded). **Accepted as physical (Adam, 2026-12-01).** |
| ~~`StateCap s.disputes`~~ | the dispute sets ψ fit `usize` collections | **no longer a hypothesis** | derived (`Refines.JamBlock.Discharge.stateCap_of_inv`): `PsiBound` (ψ ≤ 32τ) with the Rust slot τ < 2^32 (a `u32`, `psiBound_cap`) and `h64` |
| `hser : SerialFits s` (#176) | the serialized state's components and entry count fit `usize` | physical | per-component reasons in README (#176) **accepted as physical (Adam, 2026-12-01)** |
| `hBA : BlockAccOK P c chain σ B` | for this block's accumulation: (1) `AccGasOK`: total accumulation gas < 2^63, and every service's accumulation gas statistic G(s) < 2^64 (`AccStatsGasFit`, the paper's ℕ_G; replaced g < 2^36 on 2026-12-02); (2) `BlockRoom`: every Δ₁ run of every round has room for `new`'s service-id search (`IdRoom`, findings F8); the round balance totals < 2^64 are derived from it and `StateInv`'s `BalanceBound` (`accFits_of_total`), not assumed; (3) each round's service inputs fit memory, and the accounts have room for the round's provisions; (4) the final accounts have room for 256 more preimages | **assumed** (per block) | not implied by the chain invariant or the block limits. #204 (R4: testing; in CI since 2026-12-01, vectors pinned at `af66762`) measured only the gas g of (1) and the total balance (a consequence of (2) with `BalanceBound`, not (2) itself) on 1000 trace blocks; (2), (3) and (4) were not looked at. (1) depends on the state's χ_Z, not on the block: a privileged `bless` plus deferred transfers to oneself can break `AccStatsGasFit` from g ≈ 2^37.1, and there the Rust wraps G(s) modulo 2^64 while jam-lean does not. **Its definition is accepted (Adam, 2026-12-01).** The entry-count part was removed (now derived: `accumulate_entries_lt_usize`) |
| `hAC : AcctCap P c chain σ B` | no account holds more than about 1.8 × 10^19 storage entries at any round of the block's accumulation (`EntriesFit` at every round) | **physical capacity, assumed per block** | Since 2026-12-01; before, it was `FootprintInv` at every round (entry count ≤ `items`), an invariant nothing in Lean establishes (it fails only by a `forget` after a storage/request state-key collision, findings R2). The proofs only ever used the capacity bound it implied, so that bound replaced it |
| `hSrs : SrsRepr S srs` | the parsed SRS is jam-lean's `srs` | **trusted input: the SRS bytes** | `srs_parse_spec` gives `SrsRepr` for any SRS `srs::parse` returns; the bytes are checked in CI (`scripts/check-srs.sh`) to be ark-vrf's published file (`https://github.com/davxy/ark-vrf` tag v0.1.0, commit `bf2d1cf`, `data/srs/bls12-381-srs-2-11-uncompressed-zcash.bin`; sha256 `1d7d27e4…3c7d`); that ark-vrf's file is the Zcash ceremony's output is trusted |
| `hanc : chain.ancestors = ancestors.map header` | names jam-lean's chain: its retained headers are the ones the Rust receives | definitional | satisfiable for every input |
| chain only: `hE : 0 < E` | the epoch length is positive (needed to carry `StateInv` from block to block, `stateInv_preserved`) | parameter fact | kept separate from `ParamsOK` (Adam, 2026-12-01); true for full, tiny and fuzz |
| chain only: `hlen : \|anc\| + \|blocks\| ≤ usize::MAX` | the retained headers stay a `&[Header]` slice as the chain grows | physical | accepted as physical (Adam, 2026-12-01); `runChain` is defined to panic on a longer list |
| chain only: `WChainOK` (per block: `hBA`, `hAC`, `hser`), `WBlockOK` (per block: `hsort`, `hu`, `hgfit`, `hxparts`), `hfit` over every header | the block-level hypotheses, at each block and at jam-lean's intermediate state | as the block-level rows | as the block-level rows, at every block |
| recompiler only: `hrt : NativeRuntime' target rtI` | the native runtime (signal handling, memory mapping) meets its contract | **trusted** (H6) | its existing README row |

**No longer hypotheses** (proved inside the assembly):
- every crypto refinement, and Ψ_M (interpreter);
- the guarantees facts `hgo` (`throughGuarantees_go`);
- π′_C's and π′_S's fits (`coreStats_fits_bridged`, `sfits_of`);
- the statistics bound `hSB` (`StateInv.stats`);
- the final accounts' entry counts (`accumulate_entries_lt_usize`);
- the stage invariants ρ‡ and ψ′ (`StageInv`);
- \|κ′\| < 2^32 (`hκ`: `safroleStage_active_lt`, from L1 and `ParamsOK.validators`);
- `KnownFits` (`knownFits_of_inv`, from L8, S4, S4b, S1 and `ParamsOK.knownLim`);
- the ring domain (computed);
- H_R's and H_X's inputs (the wrapper computes `state_root` (#176) and `extrinsic_hash` (#182): `hroot`, `hxh` gone);
- `hxfit` (from `hxparts`).

**Witnesses (reject path only).** `Refines.JamBlock.Wrapper.import_block_spec_witness` (and the
chain's `import_chain_wrapper_witness`) satisfy every hypothesis but `h64` at the witness state `s0`,
the empty block `b0`, tiny parameters (ring domain 512) and the empty SRS (`srsRepr_empty`), with
`SerialFits s0` (`witness_hser`) and `hxparts` (`witness_hxparts`). Under the real crypto jam-lean
**rejects** `b0` (its seal is not a real signature), so the `Ok`/`StateInvR` branch of the conclusion is
never instantiated. `hsort`, `hgfit`, `BlockAccOK` and `AcctCap` hold there only trivially (no
guarantees, no accounts), and accumulation is not exercised. The only accepting witness is
`Refines.JamBlock.Witness.import_block_with_spec_witness_accepting`: `import_block_with` under a model
crypto, on the same empty block and account-free state. An accepting witness for the wrapper (real
crypto, a real seal) is not built: the R4 trace evidence stands in for it (Adam, 2026-12-01). That evidence is #204 (`crates/jam-vectors/tests/traces.rs`): the compiled Rust `import_block`, with the real crypto, reproduces the trace's post-state root for all 1000 blocks of the v0.8.1 trace vectors (jam-test-vectors PR #117 at `af66762`), at the `tiny081` parameters. It is testing, not proof, and narrower than a witness: the test is `#[ignore]` and not run in CI; the vectors are neither pinned nor fetched (whether to pin them is Adam's later call); the traces contain no invalid block, so the reject path is not exercised; and no hypothesis is checked as a stated predicate: of the bounded quantities only `BlockAccOK`'s gas `g` and the total balance were measured (the largest total balance is exactly 2^64 − 1).

## What is *not* proved (R5)

- **Security of the cryptography.** We prove that the Rust Blake2b, Keccak, Ed25519 and Bandersnatch
  code computes the same function as jam-lean's model of it. We do not prove that the schemes are
  secure: collision resistance, unforgeability, VRF uniqueness or anonymity.
- **The shipped SRS.** CI checks that the SRS file is byte-equal to ark-vrf's published file (tag
  v0.1.0, sha256 `1d7d27e4…3c7d`, `scripts/check-srs.sh`). That ark-vrf's file is the Zcash
  powers-of-τ ceremony's output is trusted (`hSrs`).
- **`AcctCap`.** A capacity bound (fewer than about 1.8 × 10^19 storage entries per account), assumed
  per block. No collision-resistance assumption remains.
- **`BlockAccOK`, per block.** Assumed; not checked as a stated predicate (#204 measured only g and the
  total balance on the trace vectors, outside CI). Its gas conjuncts, g = max(G_T, G_A·C + Σχ_Z) < 2^63
  and every service's gas statistic G(s) < 2^64 (`AccStatsGasFit`), are not implied by `StateInv`.
  A privileged `bless` of χ_Z = {A ↦ 2^64 − 1} plus a deferred transfer from A to itself gives
  G(A) = 2^64 + 999 in jam-lean, which the Rust wraps to 999: there the Rust and jam-lean differ
  (and the paper's state cannot be serialised, A78), and the theorems say nothing about such blocks.
- **Memory exhaustion.** The physical bounds compare sizes with `usize::MAX`, not with available
  memory; a failed allocation aborts, and Aeneas does not model it.
- **The start state.** The theorems hold for any starting state satisfying the invariant: `hI`
  (`StateInv`) and `hs` (`StateInvR`) are stated assumptions on the state the theorem starts from
  (Adam, 2026-12-01; no proved state checker before the announcement). Their preservation is proved (`StateInv`'s given `0 < E` and the block's `BlockAccOK`); that a real genesis or loaded state satisfies
  them is not (only the synthetic `stateInv_minimal` and `s0`).
- **32-bit targets.** `h64` excludes them; the crates refuse to compile for them.
- **Stack depth.** Aeneas does not model the stack; input-controlled recursion is written as loops,
  with regression tests on a 2 MB thread (README, "Stack depth is outside the theorems").
- **The caller.** Whatever builds the `State` and the ancestor slice and loops over blocks: the chain
  theorems' loop is a Lean model (`Chain.runChain`), not Rust.
- **Per-block hypotheses along a chain.** The chain theorems (core child) carry `StateInvR` and
  `StateInv` from block to block, but still assume the per-block hypotheses (`BlockAccOK`, `AcctCap`,
  the physical bounds) at every intermediate state.
- **The τ-dependent bounds.** The dispute-set bound `PsiBound` (ψ ≤ 32τ) is part of the chain
  invariant; with the Rust slot a `u32` (τ < 2^32) it gives `StateCap` (`stateCap_of_inv`).
- **The block decoder.** `BlockSorted` is a hypothesis of `import_block_spec_interp`; for decoded blocks it is discharged in `Refines.JamBlock.Decoded.import_block_spec_decoded`. That corollary is about a block the Rust decoder returned (`ok (some b)`): it says nothing when the decoder returns `none` (including the `CoresFit` case, a core index of 2^16 or more, which the Rust decoder rejects and jam-lean decodes and then rejects), it does not compose `decode_block_spec` into its statement, and no Rust function decodes and then imports.
- **jam-lean = the Gray Paper.** jam-lean is trusted as the model of v0.8.1, including its readings of
  the cryptography (`.vectors`, ZIP-215). We prove agreement with jam-lean, not with any other
  implementation. Only v0.8.1. jam-lean's audit `docs/audits/2026-12-01-gp-v0.8.1-block-import.md`
  (model commit `44eb090`, our pin `de9fc64` plus a `Params.fuzz` change) found no deviation in block
  import and the block codecs; it does not cover the PVM instruction semantics or JamCrypto, and it
  lists paper ambiguities the model resolves by one reading.
- **Anything outside block import:** networking, block authoring, fork choice and finality (GRANDPA),
  work-package refinement and auditing, availability/erasure coding, timing, performance.
- **The recompiler headline only:** LNSym's ARM64 semantics and the native runtime contract (H6) are
  trusted; the interpreter headline does not depend on them.

## Decisions (Adam, 2026-12-01)

1. `h64`: accepted as a stated platform assumption (64-bit target).
2. The residual **physical-capacity** category (`hfit`, `hu`, `hxparts`, `hgfit`, `SerialFits`,
   `hlen`, and the decoder's `hcap`): accepted as physical hypotheses.
3. `BlockAccOK`'s definition: conjuncts (1)–(4) above, accepted as defined.
4. `hE : 0 < E`: kept as a separate hypothesis, not moved into `ParamsOK`.
5. An accepting wrapper witness under the real crypto: not built; the R4 trace evidence stands in
   for it.
6. `acc_seq` becomes a loop (a follow-up after this PR); the top-level statement does not change.
