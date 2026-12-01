# Pre-announcement audit of the block-import claims (2026-12-01)

An independent read of what jam-rs-verified claims about block import, at `main`
`a30593bd085418d8930914155ee08d40b73fec10` (#213), against the Lean statements, the Rust, the
pinned jam-lean (`de9fc64`) and CI. It is the gate before the README framing and the announcement.
Read-only: no README, Lean or Rust was changed.

**Follow-up.** S1–S5 and N1, N2, N4, N5, N8, N9 were applied in the docs PR after #216; N3, N6 and N7
remain open (`docs/HANDOFF.md`).

## Method and limits

- Read first, in this order: README rows 24–32 and the jam-block preconditions rows (101–142), the
  trusted-base prose (282–445), `docs/block-import-claims-draft.md`; then the statements in
  `lean/Refines/JamBlock/{Wrapper,Closed,Decoded,ChainWrapper,Chain,Discharge,StateInvChain,TraceSorted,Witness,Params}.lean`,
  `lean-isa/RecompArm64/BlockImport.lean`, `lean/Refines/JamRecompRt/{PsiM,HostLoop}.lean`, the
  definitions of every hypothesis (`StateInv`, `StateInvR`, `SerialFits`, `BlockSorted`,
  `BlockAccOK`, `AcctCap`, `EntriesFit`, `AccGasBound`, `BlockRoom`, `IdRoom`, `ParamsOK`,
  `NativeRuntime′`, `NativeCallAt`), the bridges (`stateOf`, `blockOf`, `extrinsicOf`, `importTrace`,
  `blockErrorOf`, `Lifts`, `paramsOf`), `ringDomainOf`, `importChainWith`; jam-lean's
  `importBlockWith`, `Chain`, `State`, `Params`, `Crypto`, `cryptoFor` at the pin; the Rust
  `import_block` (`crates/jam-block/src/import.rs:680`), every crate's non-path dependencies, the
  `compile_error!` guards, `crates/jam-recomp-native/src/lib.rs`; `scripts/extract.sh`,
  `.github/workflows/ci.yml`, both `AxiomCheck.lean` files; Aeneas's `WP.spec` at the pinned tag.
- Only then read `docs/audits/2026-12-01-block-import-claims.md` and
  `docs/audits/2026-12-01-trust-and-hypotheses.md` and checked their findings (table below).
- Searched `lean/` and `lean-isa/` (all `.lean`, `Generated/` included) for `axiom`, `opaque`,
  `implemented_by`, `@[extern`, `native_decide`, `sorry`, `admit`, `ofReduceBool`, `unsafe def`,
  `skipKernelTC`, `decide +native`: none outside the two AxiomCheck docstrings.
- Axioms: taken from CI on this commit (run 46714906127). I did not build Lean locally. The
  lean-isa job passed with "2009 theorems checked"; the `lean/` job's count is in the PR.
- Every fully qualified name the README and the draft cite (425) resolves to a declaration in
  `lean/` or `lean-isa/` (the 18 my grep missed are namespaces, structure fields or primed names, each
  checked by hand).
- Not done: I did not re-prove anything, run mutants, or re-read jam-lean against the paper.

## Result

**No blocker.** No README or draft sentence about the headline theorems is contradicted by the
Lean: the 14 hypotheses of `Refines.JamBlock.Wrapper.import_block_spec_interp` are exactly the 14 the
README lists, each with a preconditions row; the conclusion is what row 30 says; the bridges are
field-by-field, cover every jam-lean field, and do not make the equality vacuous; the axiom check
covers both Lean projects. The findings are places where the README or the draft says more than is
true about the trusted base or the spec side (S1–S4), is stale (S5), or is loose (nits). One
constraint applies to the announcement text rather than to the README (A1).

## Findings

### Should fix

**S1. jam-lean's audit does not cover the whole jam-lean ↔ paper link, and audited a different commit.**
`README.md:30` (end of the Not-proved list): "and that jam-lean models the Gray Paper (jam-lean's own
audit, `docs/audits/2026-12-01-gp-v0.8.1-block-import.md` in jam-lean, covers that link)". Same in
`docs/block-import-claims-draft.md:153–154`.
- That audit's "Not covered" section excludes PVM instruction semantics, Services and JamCrypto
  internals, the work-package and accumulate-input encodings, and the state decoder. Ψ_M (the PVM)
  and all the cryptography are on the headline's path.
- It audited model commit `44eb090`; this repo pins `de9fc64` (`lean/lakefile.lean:19`). They
  differ only in `JAM/Params.lean` (`Params.fuzz`'s G_T and G_R, see N6), so the audit's conclusions
  about the import logic apply to the pin, but the README should say so.
- It records three paper ambiguities resolved silently by the model (its N1–N3), one of which (N2)
  can change a service's accumulation result.

Suggested text: "that jam-lean models the Gray Paper is trusted. jam-lean's audit
(`docs/audits/2026-12-01-gp-v0.8.1-block-import.md`, model commit `44eb090`, which differs from our pin
only in `Params.fuzz`) found no deviation in block import and the block codecs; it does not cover the
PVM instruction semantics or the cryptography (JamCrypto), and it lists paper ambiguities the model
resolves by one reading."

**S2. The trusted-base paragraph omits the spec-side choices that are part of the statement.**
`README.md:290–306` ("What is proved and what is trusted") names rustc/LLVM, Charon, Aeneas and its
std models, the Lean kernel and toolchain, and "that jam-lean faithfully models the Gray Paper
v0.8.1". The conclusion of every headline is about `JAM.importBlockWith P (JAM.cryptoFor srs
(ringDomainOf P))`, which also fixes:
- jam-lean's readings of the cryptography where the paper defers to drafts: `cryptoFor` uses
  `rd := .vectors` (Draft 35 as its test vectors read it, not its prose; jam-lean `JAM/Model.lean`
  module doc calls this "an assumption"), ZIP-215 for Ed25519, the Thin VRF;
- `ringDomainOf P = domainSize (3·C)` (`lean/Spec/BlockImportClosed.lean:21`), a definition in this
  repository, not jam-lean. At `Params.full` it gives jam-lean's own `JAM.crypto srs`
  (`cryptoFor_full`); at tiny and fuzz it is this repo's choice (512), matching the vectors.
The trust audit raised this (its summary item 8, §2.3); it is still absent from the README prose. The
crate rows (`README.md:49`, `:51`, `:74`) mention `.vectors`, but the trusted-base paragraph, which a
reader of the announcement will read, does not.

**S3. The chain theorem's target is this repository's fold, called "jam-lean's".**
`README.md:32`: "returns jam-lean's `Spec.BlockImport.importChainWith P (cryptoFor srs
(ringDomainOf P))` (`importBlockWith` folded over the blocks, …)". `importChainWith` is defined in
`lean/Spec/BlockImportChain.lean:20`, in this repo. It is a five-line fold and plainly right, but it
is a definition the reader trusts, and jam-lean's `Chain` does not define it. Suggested: "returns this
repo's fold of jam-lean's `importBlockWith` (`Spec.BlockImport.importChainWith`, …)". The trust audit
named it (§2.3, item 8).

**S4. "Preservation proved" for `StateInv` omits its hypotheses, and the block headline does not export it.**
`README.md:126` (`hI` row): "kept by a block: `Spec.StateInv.stateInv_preserved`,
`Refines.JamBlock.Discharge.stateInv_preserved_of`"; `README.md:30`: "that a real genesis or loaded
state satisfies them is not proved (only their preservation by a block is …)"; draft `:139`: "Their
preservation is proved".
- `Spec.StateInv.stateInv_preserved` (`lean/Spec/StateInv/Chain.lean:19–23`) takes `hE : 0 <
  epochLen` and `BlockRoom` at the block's accumulation; `stateInv_preserved_of`
  (`lean/Refines/JamBlock/StateInvChain.lean:18–21`) takes `hE` and `BlockAccOK`.
- `import_block_spec_interp`'s postcondition exports `StateInvR` and `ReportSorted`, not `StateInv`.
  Only the chain theorems carry `StateInv` forward (under `hE` and each block's `hBA`).
So for a single block, "the invariant is preserved" is a separate theorem with two more hypotheses.
Suggested: "kept by a block that jam-lean accepts, given `0 < E` and the block's `BlockAccOK`
(`stateInv_preserved_of`); the chain theorems carry it".

**S5. The draft's description of `hI` is stale after #213.**
`docs/block-import-claims-draft.md:80`: "the chain invariant S1–S5, R1–R5 and L1–L8: bounded ρ, ψ, β,
ready queue, ξ, balances, deposits, statistics, validator-set lengths". `StateInv`
(`lean/Spec/StateInv/Def.lean`) has S1–S5, S4a, S4b, S6a (`BalanceBound`), R-c (|χ_Z| ≤ ⌊2^32/12⌋) and
L1–L8; there is no R1–R5, and the deposit field (S6b) was dropped on 2026-12-01 (README row 126 says
so). Also draft `:40`: "The crypto is fixed to jam-lean's closed model `JAM.cryptoFor srs
(ringDomainOf P)`": jam-lean's closed model is `JAM.crypto srs` (domain 2048); the two agree at
`Params.full` only (`cryptoFor_full`). And draft `:41` "sized by the chain's validator count": it is
sized by 3C, which is V for the three parameter sets.

### Nits

- **N1. `BlockAccOK` (3) is described without its entry-count part.** `README.md:127`: "(3) has each
  round's service inputs fit memory and room for the round's provisions". `RoundJ`
  (`lean/Refines/JamBlock/Discharge.lean:99–103`) also requires every merged account's
  `entries.size < Usize.max` at every round. The "final accounts' entry counts … derived" remark is
  right for the final state only.
- **N2. The `SerialFits` row's 32-bit reasoning is stale.** `README.md:142`: "64-bit targets satisfy
  it for far larger states, but that is not proved: Aeneas keeps `usize`'s width abstract, so only
  2^32 − 1 ≤ `Usize.max` is known", and the C(3)/C(5) sentence about "a 2^32 − 1 address space". Every
  theorem carrying `SerialFits` also carries `h64`, under which `Usize.max = 2^64 − 1`. The row also
  calls it "undischarged" in bold before "Accepted as a physical hypothesis".
- **N3. `SrsRepr` has no uniqueness lemma** (trust audit B3, open). `lean/Refines/JamRing/Srs.lean:18`.
  It does not weaken the theorem (a relation relating one Rust SRS to two jam-lean SRSs would make the
  conclusion stronger), but it is a bridge-like relation outside `Bridge/` without the injectivity
  lemma the bridge rule asks for.
- **N4. `RhoInv` inside `StateInvR` carries a capacity bound** (trust audit B4, open): the report
  encoding fits a `usize`. Harmless; it is a physical bound filed under a type invariant.
- **N5. The `Decoded` docstrings still say "from the received octets"** (claims audit M9).
  `lean/Refines/JamBlock/Decoded.lean:5`, `:118`. The README row (`:30`) qualifies it correctly.
- **N6. The pinned `Params.fuzz` is pre-PR-225.** At `de9fc64`, G_T = 875,000,000 and G_R =
  1,250,000,000; jam-lean `44eb090` changed them to 4,112,500,000 and 5,875,000,000. `paramsOK_fuzz`
  is about the old values. Fuzz parameters are test configuration, so this affects the fuzz target,
  not the headline. A jam-lean pin bump is its own PR (CLAUDE.md, "Pins").
- **N7. No Rust `Params` value is shown to bridge to `Params.full`.** `paramsOK_full` is about
  `JAM.Params.full`; the theorem needs `ParamsOK (Work.paramsOf rp)`. Only `paramsOf_rpTiny` exists
  (`Witness.lean:81`). By inspection every full value fits its Rust field (`u32`/`u64`), so an
  `rpFull` with `paramsOf rpFull = Params.full` by `rfl` would close it.
- **N8. The trusted crate's `unsafe` count.** `README.md:421–426`: "It has 6 `unsafe` sites". Outside
  tests, `crates/jam-recomp-native/src/lib.rs` has unsafe at :20, :53, :75, :99, :126, :138, :179,
  :198 (`libc::abort` in `install`) and :235. The README's list covers them by grouping except
  `install`'s `abort`, which appears only under "the libc wrappers". Say "these unsafe items" rather
  than a number, or count `install`.
- **N9. Memory exhaustion omits the `isize::MAX` limit.** `README.md:30` ("memory exhaustion") is
  right that a failed allocation aborts; Aeneas's `Vec` is also bounded by `Usize.max`, where Rust
  limits an allocation to `isize::MAX` bytes (trust audit §2.2). Both are beyond any real machine.
- **N10. Witness text without a theorem** (claims audit N2, unchanged): "under the real crypto
  jam-lean rejects `b0`" (`README.md:30`) is stated as not a theorem, which the README says. Fine as is.

### Announcement constraint (not a README defect)

**A1. "For any starting state satisfying the invariant" must not read as the only assumption.**
Besides `hI` and `hs` on σ, the theorem takes `hser` (`SerialFits`) of σ, and `hBA`/`hAC`, which are
stated over jam-lean's run of this block from σ. `BlockAccOK`'s gas conjunct,
max(G_T, G_A·C + Σχ_Z) < 2^36 (`lean/Spec/JamAccumulate/Fits.lean:73`,
`lean/Refines/JamAccumulate/Stf.lean`, `AccGasBound`), is a property of σ's χ_Z, not of the block: a
state satisfying the invariant can fail it for every block, and once a `bless` raises Σχ_Z past about
6.5 × 10^10 the theorem covers no later block. README row 30 says all this; a one-line announcement
must at least say "plus per-block conditions on accumulation and machine-size bounds".

## Earlier audits: status at `a30593b`

| Finding | Status |
|---|---|
| Trust audit 1: `AcctCap` assumed `FootprintInv` | **Fixed** (#213): `AcctCap` is `EntriesFit` at every round, a capacity bound (`Discharge.lean:176`); README row 128 matches. |
| Trust audit 2: `BlockAccOK` (2) mislabelled as a balance bound | **Fixed**: README row 127 and `Discharge.lean:146–157` say `BlockRoom`. |
| Trust audit 3 / B5: no way to establish start-state hypotheses | **Disclosed** (Adam, 2026-12-01): README row 30 "the start state", row 126. Still true. |
| Trust audit 4: `NativeRuntime′` over every module | **Fixed** (#213): premise `compile blob = ok m` (`PsiM.lean:38–43`). |
| Trust audit 5 / claims M8: `AccGasBound` too strong, fails permanently | **Loosened** to 2^36 and **disclosed** (README row 30, 127). The permanent-failure mode remains (A1). |
| Trust audit 6: no 32-bit guard | **Fixed**: `compile_error!` in `jam-collections`, `jam-hash`, `jam-block` (`lib.rs:60`, `:408`, `:67`). |
| Trust audit 7 / B1 / B2 / claims M5: outputs not in bridges' injective range | **Fixed**: `ReportSorted` and `StateInvR` in the postconditions of the wrapper, `Closed`, `Decoded`, ARM64 and chain theorems; `TraceSorted.import_block_lift_injective`. |
| Trust audit 8: unstated trust (Vec model, stack, crypto readings, `ringDomainOf`, `importChainWith`, LNSym fork) | **Partly fixed**: memory exhaustion, stack depth and the LNSym fork are in README. Crypto readings, `ringDomainOf` and `importChainWith` are not (S2, S3); `isize::MAX` not (N9). |
| Trust audit 9 / §5 stale README | **Fixed**, except the `SerialFits` row's 32-bit sentence (N2). |
| Trust audit B3 (`SrsRepr` uniqueness), B4 (`RhoInv` capacity) | **Open** (N3, N4); low. |
| Trust audit B6–B8 | Unchanged; noted only, no action asked. |
| Trust audit "smaller": `Bridge/JamAccumulation.lean:16` "No theorem uses these bridges yet"; Rust cites a missing `docs/recompiler-runtime.md` | **Still stale** (`JamAccumulation.lean:17`; `crates/jam-recomp-rt/src/{lib,native_mem,psi_m}.rs:1`). Doc-only; not in any claim. |
| Trust audit §2.4: `as_ptr` for written buffers | **Fixed** (#212). |
| Claims M1 (chain loop is Lean) | **Fixed**: README row 32 says so in bold. |
| Claims M2 (hypothesis list) | **Fixed**: row 30 lists all 14, each with a row. |
| Claims M3 (`hE`, `hlen`) | **Fixed**: row 32, rows 134 and draft `:93–94`. |
| Claims M4 (R4 evidence not on main) | **Fixed**: `crates/jam-vectors/tests/traces.rs` is on main; README states it is `#[ignore]`, not in CI, vectors unpinned. |
| Claims M6, M7 | **Fixed**: trusted-base and "not proved" lists updated. |
| Claims M9 | README fixed; Lean docstrings not (N5). |
| Claims N1–N4 | N1 moot; N2 disclosed (N10); N3 not rechecked; N4 fixed (row 30 and 32 say "no panic and no divergence"). |

## Claims that hold

- **The headline statement.** `Refines.JamBlock.Wrapper.import_block_spec_interp`
  (`Wrapper.lean:127–152`) has exactly the 14 hypotheses README row 30 lists (`hSrs`, `hanc`, `hfit`,
  `hsort`, `hs`, `hser`, `hxparts`, `hu`, `h64`, `hP`, `hgfit`, `hI`, `hBA`, `hAC`), and its conclusion
  is Aeneas's total-correctness triple (`WP.spec`, not `dspec`): the Rust returns `ok` (no panic, no
  divergence, in the model), `Lifts` relates the result to `JAM.importBlockWith P (cryptoFor srs
  (ringDomainOf P)) chain (stateOf s) (blockOf b)`, and on `Ok` σ′ has `StateInvR` and every trace report
  `ReportSorted`.
- **The Rust is what the README says.** `import_block` (`crates/jam-block/src/import.rs:680–703`)
  computes the state root and H_X with the proved Blake2b and the domain as `domain_size(3C)`, and
  instantiates Blake2b, Keccak, Zip215⟨Sha512⟩, the Thin VRF and the ring VRF; `Sha512Impl`, `Shake`
  and `Interp` are unit structs. No `cfg` switches between extraction and build; no `unsafe` in the
  extracted crates; the extracted crates depend only on workspace crates.
- **`Lifts` is exact.** Success maps to `.ok (f a)`, failure to the same jam-lean error through
  `blockErrorOf`, which is injective and maps only `Internal` to `none`, so `Internal` is proved
  unreachable (`Bridge/JamBlockError.lean`).
- **The bridges are not lossy where it matters.** `stateOf` sets all 27 `JAM.State` fields,
  `paramsOf` all 29 `JAM.Params` fields, `blockOf`/`extrinsicOf` every block field, `importTrace` both
  trace fields, each from the Rust value; `JAM.Chain` has only `ancestors`, so `hanc` names the chain
  completely. Injectivity: `stateOf_injective` (under `StateInvR`), `blockOf_injective` (under
  `BlockSorted`), `importTrace_injective_of_sorted`, `blockErrorOf_injective`.
- **No cryptographic hypothesis.** Every primitive is the proved instance; the one crypto input is
  `hSrs`, and `srs_parse_spec` reduces it to "the bytes are the published SRS".
  `hAC` is a capacity bound, not collision resistance.
- **Hypothesis definitions match their rows**: `AcctCap` = `EntriesFit` at every round;
  `BlockAccOK` = `AccGasBound` (g = max(G_T, G_A·C + Σχ_Z) < 2^36) ∧ `BlockRoom` (`IdRoom`) ∧ `AllJ` ∧
  preimage room (modulo N1); `SerialFits` = C(1)–C(16) and the entry count; `ParamsOK` = the nine bounds,
  decided for full, tiny, fuzz. `BalanceBound` is `total < 2^64`, consistent with the R4 maximum of
  2^64 − 1.
- **Decoded corollary.** `import_block_spec_decoded` (`Decoded.lean:123`) replaces `hsort`, `hxparts`,
  `hu`, `hgfit` and the block's own `hfit` by `he`, `hc`, `hcap`, and keeps `hfitA`, as README says,
  with the stated limits (no `none` case, no composition with `decode_block_spec`).
- **ARM64.** `Recomp.Arm64.import_block_wrapper_spec` (`lean-isa/RecompArm64/BlockImport.lean:137`)
  has the headline's hypotheses plus `hrt : NativeRuntime′ target rtI`; `_model` discharges `hrt` with
  a Lean model runtime, which shows satisfiability only, as README says.
- **Chain.** `ChainWrapper.import_chain_spec_interp` takes `hSrs`, `h64`, `hP`, `hE`, `hanc`, `hs`, `hI`,
  `hlen`, `hfit` over every header, `WBlockOK` per block and `WChainOK` per jam-lean-accepted prefix;
  `runChain` is a Lean function, as README says in bold.
- **Witnesses claim no more than they show.** `import_block_spec_witness` takes `h64` and discharges the
  other 13 at `s0`, `b0`, tiny, empty SRS; README says the `Ok` branch is not instantiated under the
  real crypto and that `hsort`, `hgfit`, `BlockAccOK`, `AcctCap` hold trivially there. The accepting
  witness is under a model crypto, as stated.
- **Axioms and stand-ins.** No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`,
  `implemented_by` or `extern` in `lean/` or `lean-isa/`. `lean/AxiomCheck.lean` covers every module
  under `Refines/`, `Spec/`, `Bridge/`, `Recomp/`; `lean-isa/AxiomCheck.lean` covers `RecompArm64/` and
  `BinarySpike/`; both allow only `propext`, `Classical.choice`, `Quot.sound` and fail on a
  missing module. CI regenerates `lean/Generated` and fails on a difference. On `a30593b` the lean-isa
  check passed (2009 theorems).
- **32-bit.** `h64` is exactly "64-bit" (Aeneas's width is `System.Platform.numBits`), and the crates
  refuse to compile otherwise.

## Where mutation-testing results matter

The mutants session's results should be read against the proofs for:
- `crates/jam-recomp-native` (trusted, not extracted): no proof kills its mutants, only its ARM64
  tests; a survivor there is a real gap in the ARM64 variant's evidence.
- the R4 trace test is `#[ignore]`, so no mutant is killed by it in CI; survivors in accumulation and
  statistics code should be checked against the proofs by hand, not dismissed as "covered by traces".
- the test-only state decoders (`crates/jam-vectors/tests/traces.rs`, and the fuzz target's copy in
  #215): unproved, and they are how the start state reaches `import_block` in every run so far.

## Proposed announcement paragraph

What I would stand behind, from the above and the trust audit's §6 (updated: gas bound 2^36,
`AcctCap` as a capacity bound, the ARM64 contract over compiler output):

> jam-rs-verified (commit `a30593b`) is a Rust implementation of JAM block import with a
> machine-checked Lean 4 proof that its `import_block` function computes exactly what jam-lean, a
> Lean model of Gray Paper v0.8.1 (commit `de9fc64`), computes with `importBlockWith`. The proof is
> about the Rust as translated to Lean by Charon and Aeneas. The cryptography is not assumed: Blake2b,
> Keccak, SHA-512, Ed25519 (ZIP-215) and the Bandersnatch Thin and ring VRFs are this repository's own
> Rust, proved equal to jam-lean's Lean implementations, and the PVM is a proved interpreter. On a
> 64-bit target, for protocol parameters meeting nine stated bounds (the full, tiny and fuzz sets
> do), for any starting state that satisfies the stated chain invariant, and for any block the Rust
> decoder returns, the function returns without panicking, with the same post-state and trace, or the
> same error, as jam-lean. This holds under further per-block assumptions: accumulation's gas limit
> below 2^36 (a property of the state that, once exceeded, stays exceeded), room in the service-id
> space and account dictionaries, and sizes that fit a 64-bit word. Every theorem uses only Lean's
> three standard axioms. We trust rustc and LLVM, Charon, Aeneas and its models of `Vec` and slices
> (which do not model running out of memory or stack), and the Lean kernel; that jam-lean models the
> paper faithfully, including its readings of the ring-VRF draft and Ed25519; and that the SRS file is
> the published one. We have not proved that a real genesis or loaded state satisfies the invariant
> (each block preserves it), nor anything about cryptographic security, and accepted blocks under the
> real cryptography are tested, not proved: the compiled Rust reproduces all 1000 blocks of the v0.8.1
> trace vectors. A variant runs the PVM through a proved ARM64 recompiler; it also trusts an ARM64
> model (our fork of LNSym) and a contract for the small unverified runtime that maps and calls the
> generated code.

Notes on the wording:
- "the stated chain invariant" carries Adam's decision (`hI`, `hs` as assumptions); the next sentence
  is what A1 requires.
- "for any block the Rust decoder returns" uses `import_block_spec_decoded`, which removes four of the
  block hypotheses; the headline's own form says "any block" with `hsort`, `hu`, `hgfit`, `hxparts`.
- "each block preserves it" is true of `StateInvR` from the block theorem and of `StateInv` from
  `stateInv_preserved_of` under `0 < E` and the block's `BlockAccOK` (S4); in an announcement this
  level of detail can stay in the README.
- If S1 is not fixed first, do not cite jam-lean's audit as covering the paper link.
- At full parameters the target is jam-lean's closed model `JAM.importBlock` with `JAM.crypto srs`
  (`cryptoFor_full`); at tiny and fuzz the ring domain (512) is this repo's choice, matching the test
  vectors (S2). Worth one footnote if the announcement names a parameter set.
