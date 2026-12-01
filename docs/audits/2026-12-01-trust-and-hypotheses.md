# Block import: what is assumed and what is trusted (2026-12-01)

An independent, adversarial reading of the block-import theorems on `main` at `bbca0c0`. It
changes no code, proof or README. It builds on `docs/audits/2026-12-01-block-import-claims.md`
(findings M1–M9, N1–N4 there are cited, not repeated).

Theorems in scope:

| Short name | Lean name | File |
|---|---|---|
| W | `Refines.JamBlock.Wrapper.import_block_spec_interp` | `lean/Refines/JamBlock/Wrapper.lean` |
| C | `Refines.JamBlock.Closed.import_block_spec_interp` | `lean/Refines/JamBlock/Closed.lean` |
| D | `Refines.JamBlock.Decoded.import_block_spec_decoded` | `lean/Refines/JamBlock/Decoded.lean` |
| Ch | `ChainWrapper.import_chain_spec_interp` | `lean/Refines/JamBlock/ChainWrapper.lean`, `Chain.lean` |
| A | `Recomp.Arm64.import_block_wrapper_spec` | `lean-isa/RecompArm64/BlockImport.lean` |
| Am | `Recomp.Arm64.import_block_wrapper_spec_model` | same |

## How this was checked, and what was not

- Read: every statement above, the predicates they name, the bridges, the witnesses, jam-lean at
  the pinned commit `de9fc64` (`lean/.lake/packages/jam-lean`), Aeneas's Lean library at the pinned
  commit, the Rust entry points, README, CI workflow.
- **Axioms.** Both AxiomCheck runs passed in CI on `bbca0c0`: the `lean` job ("8559 theorems
  checked"; covers W, C, D, Ch and their witnesses) and the `lean-isa` job ("2009 theorems
  checked"; covers A and Am). Each checked theorem depends only on `propext`, `Classical.choice`
  and `Quot.sound`. I relied on CI for this: a local build did not finish in time, so I did not
  run `#print axioms` myself. Greps found no `axiom`, `sorry`, `admit`, `native_decide`, `opaque`,
  `implemented_by` or `extern` in `lean/Refines`, `lean/Spec`, `lean/Bridge`, `lean/Recomp`,
  `lean/Generated`, `lean-isa`, or in jam-lean's `JAM`, `JamCrypto` and `PVM`.
- **Not read:** LNSym's sources (not present locally). The two sub-reports (bridges; ARM64 chain)
  were written by sub-agents; I re-read the definitions behind each finding I repeat here, except
  where marked "(sub-audit, not re-checked)".
- **`claude/block-import-trace-sorted`** (at `35454af`, not merged) was compared with main; see
  §5.1. Unless marked otherwise, everything in this document is about `main`.

## Summary of findings

Ordered by how much they matter for an announcement.

1. **`AcctCap` assumes the invariant it is described as deriving** (hypothesis `hAC`). README
   presents it as resting on hash collision resistance. The Lean says: "`FootprintInv` holds of
   the accounts at every accumulation round". No collision-freedom predicate exists in the
   repository. Its only real use is a capacity bound. See §1.3.
2. **`BlockAccOK` clause (2) is mislabelled.** README (preconditions table, `BlockAccOK` row) and
   the docstring in `Discharge.lean` call it a balance bound (< 2^64). The code is `BlockRoom`:
   service-id space has room at every host call (`IdRoom`). The balance bound is derived. The
   `BlockRoom` row further down the table is right. See §1.3.
3. **No proved way to establish the starting-state hypotheses for a real state.** `StateInvR s`,
   `StateInv P (stateOf s)` and `SerialFits s` are assumed of the pre-state. `State` is a
   public-field struct with no Rust decoder or checker. The theorems show import preserves
   `StateInvR` (W, D) and `StateInv` (chain), so the gap is genesis or any state loaded from disk.
   Two `StateInv` fields are indexed by the current slot (S2, S3), so a Gray-Paper-valid loaded
   state can fail them. See §1.2.
4. **The ARM64 runtime contract `NativeRuntime'` quantifies over every module, not only compiler
   output.** For arbitrary code the real CPU can fault where the LNSym model (total memory) runs
   on, so the contract as written asks more than any real runtime gives. The proof uses it only on
   the compiled module. Adding `compile blob = ok m` as a premise fixes it. See §1.6.
5. **`AccGasBound` (inside `BlockAccOK`) is very likely stronger than needed and fails
   permanently on a full-size chain** once the sum of always-accumulate gas passes about 8.8e8
   (prior audit M8). See §1.3.
6. **`h64` is honest and cannot be proved in Lean.** It should stay a hypothesis. What is missing
   is a compile-time guard in the Rust that refuses 32-bit targets. See §4.
7. **Returned values cross the `ofList` bridges without their invariant in three places**: the
   import trace (W, C, D), and both outputs of the chain theorem. See §3.
8. **Unstated trust**: the Aeneas `Vec` model has no allocation failure and no `isize::MAX` limit;
   stack depth; jam-lean's readings of the crypto; this repo's own definitions `ringDomainOf` and
   `importChainWith`; Adam's LNSym fork. See §2.
9. **README is stale in four places.** See §5.

## 1. Hypotheses

Classes used: **naming** (says which Lean value a Rust value stands for; no content),
**capacity** (a length or count fits `usize`), **parameter** (a choice of protocol constants),
**input** (a real assumption about the state or block), **platform**, **contract** (a trusted
interface).

"Witness" is the theorem that shows the hypothesis can hold. All block-level witnesses are for the
tiny parameters, the empty state `s0`, an empty block and the **empty SRS**, so they exercise the
reject path only. `import_block_with_spec_witness_accepting` (`Witness.lean:457`) is an accepting
witness, under the model crypto `cA`, not under `cryptoFor`.

### 1.1 Common to W, C, D, Ch, A

| Hypothesis | Class | Plain meaning | Witness | Stronger than needed? |
|---|---|---|---|---|
| `hSrs : SrsRepr S srs` | naming | The Rust SRS and jam-lean's SRS hold the same points. | `srsRepr_empty`, `srsRepr_witness`; `srs_parse_spec` discharges it for any SRS the Rust parser returns | No. But it is a relation with Montgomery arithmetic, defined outside `Bridge/`, with no uniqueness lemma (§3). |
| `hanc : chain.ancestors = ancestors.val.map header` | naming | jam-lean's chain is the Rust ancestor slice. `JAM.Chain` has only this field. | `witness_hanc` | No. |
| `hfit` / `hfitA` | capacity | Each retained ancestor header's encoding fits `usize`. | `witness_hfit` | Removable (§4). |
| `hs : StateInvR s` | input | The Rust state's sorted containers are sorted, and each pending report's encoding fits `usize` (`RhoInv`). | `witness_hs`, `emptyState_inv` | No, but see §1.2. |
| `hI : StateInv P (stateOf s)` | input | Twelve facts about the pre-state: bounded counts (S1–S5, L1–L8), total balance below 2^64, deposit and footprint invariants. | `witness_hI`, `stateInv_minimal` | S2 and S3 are indexed by the current slot; see §1.2. |
| `hser : SerialFits s` | capacity | Each of the 16 state components' encoding, and the entry count, fits `usize`. | `witness_hser` | Yes, partly. Since `StateInv.lengths` landed, about half of it follows from `hI` and `h64`. README's row still says no length invariants exist. |
| `h64 : 2^32 < Usize.max` | platform | `usize` is 64 bits. | cannot be witnessed in Lean (§4) | No: it is equivalent to `Usize.max = 2^64 − 1`. |
| `hP : ParamsOK P` | parameter | Nine bounds on the protocol constants. | `paramsOK_full`, `paramsOK_tiny`, `paramsOK_fuzz` (by `decide`) | Not checked bound by bound. |
| `hBA : BlockAccOK …` | input + capacity | See §1.3. | `witness_hBA` (empty accumulation only) | Yes (gas clause). |
| `hAC : AcctCap …` | input | See §1.3. | `witness_hAC` (empty accumulation only) | Mis-stated; see §1.3. |

### 1.2 The starting state

`hs`, `hI` and `hser` are about a state the caller supplies. Nothing proved produces such a state:

- There is no Rust state decoder, no `State` constructor that checks sortedness, and no Rust
  version of `checkStateInv` (only `stats_bound_ok` for S5).
- W and D export `StateInvR` of the post-state. `stateInv_preserved_of` carries `StateInv` through
  the chain theorem. `SerialFits` is re-assumed for every intermediate state in Ch (`WChainOK`).
- So the honest reading is: *for a starting state that satisfies these, and every state reached
  from it*. For genesis this is a finite check nobody has run in Lean. For a state synced from the
  network it is unverified code's job.
- `StateInv.psi` (S2) and `StateInv.belt` (S3) bound sizes by the current slot. A state that
  the Gray Paper allows but that was not grown block by block from slot 0 can violate them. The
  theorem then says nothing.

### 1.3 `BlockAccOK` and `AcctCap`

`BlockAccOK` (`Discharge.lean`) says: whenever jam-lean's stages up to guarantees succeed with
result `p`,

1. **`AccGasBound`** (input/parameter): the block's accumulation gas budget
   `max(G_T, G_A·C + Σ always-accumulate gas)` is below 2^32.
   - Stronger than needed. Its uses are vector and statistics fits; the statistics use needs
     roughly `g < 2^36`. I did not trace every use, so "2^32 is not needed" is likely, not proved.
   - At full parameters `G_A·C ≈ 3.41e9`, leaving about 8.8e8 for always-accumulate services. A
     privileged service can push the sum over, after which **no later block satisfies the
     hypothesis** (prior audit M8).
2. **`BlockRoom`** (input): at every host call in every accumulation round, the service-id space is
   not nearly full (`IdRoom`: `d.size + 43 ≤ 2^32 − 2^8 − Cminpublicindex`). This excludes a case
   the Gray Paper leaves undefined (`new` with no free id). It is **not** a balance bound.
3. **`AllJ`** (capacity): accumulation inputs' encodings, and account entry and preimage counts,
   fit `usize`.
4. (capacity) final preimage count plus 256 fits `usize`.

`AcctCap` (`hAC`) is `AllRounds … (fun e => FootprintInv e.accounts)`: at every round, every
account's recorded item count is at least its real number of entries.

- README justifies it by "no storage/request state-key collision", i.e. hash collision resistance.
  That statement is not in Lean. There is no collision predicate anywhere. The hypothesis is the
  invariant itself.
- It is used only through `entriesFit_allRounds` (a capacity bound: entry count plus a constant
  fits 64 bits), `accumulate_entries_lt_usize`, and the footprint part of `stateInv_preserved_of`.
- It is satisfiable (`witness_hAC`) only for the empty accumulation.
- Adam marked `AcctCap` final on 2026-11-30, so any change goes to him.

### 1.4 Specific to W and C

| Hypothesis | Theorems | Class | Plain meaning | Witness | Stronger than needed? |
|---|---|---|---|---|---|
| `hsort : BlockSorted b` | W, C | input | The block's sorted fields are sorted. | `witness_hsort`; discharged for decoded blocks in D | No. |
| `hxparts`, `hgfit`, `hxfit` | W, C | capacity | Extrinsic parts' encodings fit `usize`. | `witness_hxfit` | Discharged in D from `hcap`. |
| `hu : encodeUnsigned.length + 300 ≤ Usize.max` | W, C | capacity | The header's unsigned encoding fits with room for the seal. | `witness_hu` | Discharged in D. |
| `dom`, `hd : dom.val = ringDomainOf P` | C | naming | The caller passes the ring domain size the spec uses. W computes it. | `witness_spec` | No. |
| `root`, `xh`, `hroot`, `hxh` | C | naming | The caller passes the state root and extrinsic hash. W computes them. | `witness_hroot`, `witness_hxh` | No. |
| `hall : GuaranteeOk` | C | input + capacity | Each guarantee is sorted and fits. | `witness_hall` | No. |
| `h : Sha512Impl`, `k : Shake` | W | none | Zero-size trait values; the implementations are proved. | — | — |

C concludes `Lifts` only. The `StateInvR` export is in its `_inv` variant.

### 1.5 Specific to D and Ch

**D** replaces `hsort`, `hxparts`, `hu`, `hgfit` and the block's own `hfit` with:

| Hypothesis | Class | Plain meaning | Witness |
|---|---|---|---|
| `hd : decode_block bs e c = ok (some b)` | input | The block came out of the proved decoder. | `witness_decode` |
| `he`, `hc` | naming | The decoder was given the epoch length and core count of `P`. | `witness_decoded` |
| `hcap : 9·|bs| ≤ Usize.max` | capacity | The input is under about 2^60 bytes. | `witness_decoded` |

D does not say what happens when the decoder rejects, and does not compose with jam-lean's decoder
into a bytes-to-state statement (prior audit M9).

**Ch** adds:

| Hypothesis | Class | Plain meaning | Stronger than needed? |
|---|---|---|---|
| `hE : 0 < epochLen` | parameter | Epochs are not empty. | No. Could be folded into `ParamsOK`. |
| `hlen : anc.length + blocks.length ≤ Usize.max` | capacity | The ancestor list never outgrows `usize`. | No. |
| `hblk : ∀ b, WBlockOK b` | input + capacity | Each block satisfies W's per-block hypotheses. | Would follow from decoding, as in D. Ch is not stated over decoded blocks. |
| `hC : WChainOK` | input + capacity | For each prefix jam-lean accepts: `hBA`, `hAC`, and `SerialFits` of every Rust state that bridges to the reached state. | `SerialFits` as above. |

Three limits on Ch (first is prior audit M1):

- The loop is `runChain`, hand-written Lean around the extracted `import_block`. There is no Rust
  chain function.
- The right-hand side, `Spec.BlockImport.importChainWith`, is defined in **this** repository
  (`lean/Spec/BlockImportChain.lean`), not in jam-lean.
- The witness (`import_chain_wrapper_witness`) is one block. Carrying a state forward is not
  exercised. The conclusion exports no invariant of the final state.

### 1.6 Specific to A and Am

A is W with the interpreter replaced by `Recomp R`, plus:

| Hypothesis | Class | Plain meaning | Witness |
|---|---|---|---|
| `rtI : Runtime R`, `hrt : NativeRuntime' target rtI` | contract (H6) | Installing code and calling into it behaves as LNSym's semantics of those bytes say, whenever the LNSym run reaches the exit. | `Model.modelRuntime_ok h64` |

- **The contract is stated for every module meeting `ModOK`** (`PsiM.lean:37`): any byte string
  that is a whole number of words and not huge. For such code LNSym's memory is total, so its run
  can reach the exit after reading an address the real process has not mapped. A real runtime would
  fault there. The contract therefore cannot be true of the real crate as written. The proof
  instantiates it only at the compiled module, so restricting it to compiler output costs little.
  This changes a hypothesis and needs Adam's decision.
- `CodeOK` is assumed of `install`'s result although the Rust re-checks it. On failure the Rust
  returns `(0, Panic)`, a wrong answer, not an abort (sub-audit, not re-checked).
- **Am** instantiates the runtime with a Lean function that runs LNSym (`noncomputable`, uses
  `Nat.find`). It shows `hrt` is satisfiable. It says: extracted Rust plus LNSym's reading of the
  emitted bytes equals jam-lean. It says nothing about a CPU, an OS, or `jam-recomp-native`.
- No Lean term stands for the real runtime (`jam-recomp-native` is `extract = false`). The binary
  proofs that exist (`tramp_enter`, `tramp_return`, `page_len_binary`, `copy_bytes_binary`) are
  not composed into `NativeCallAt`; the composition is prose (sub-audit, not re-checked).
- Nothing in the workspace builds `import_block` with `Recomp<NativeRuntime>` outside tests and
  the benchmark (sub-audit, not re-checked).

## 2. Trusted but not stated in the theorems

### 2.1 Toolchain

| Item | Pin | What is trusted |
|---|---|---|
| Lean kernel, Mathlib | v4.36.0 | Proof checking. Three standard axioms only. |
| rustc / LLVM | nightly-2026-11-25 | That the binary behaves as the MIR Charon reads. |
| Charon | `d8d7ce8` | MIR to LLBC. |
| Aeneas | `b434e6e` | LLBC to Lean, and its hand-written models of the standard library. |
| LNSym (A, Am only) | `ascrivener/LNSym` at `ff24e6a` | ARM64 decoder and instruction semantics. This is **Adam's fork**. It adds semantics written for this project (MSUB, SMULH, UMULH, UDIV, SDIV, CLZ, RBIT, register-offset LDR/STR, TBZ/TBNZ, CCMP/CCMN); README says the last four are compared against sail-arm only. |

### 2.2 Hidden places the brief asked about

- **Axioms.** See "How this was checked". AxiomCheck walks definitions as well as proofs, so an
  axiom anywhere in the cone of a checked theorem fails it. Aeneas's library does contain axioms
  and `opaque` declarations (`Slice.get_unchecked` specs, atomics, `Pin`, `core.fmt.Formatter`).
  Generated code refers to `Formatter` only in derived `Debug` impls, which no theorem uses.
- **`partial_fixpoint`.** 494 uses in `lean/Generated`, none with a termination proof. This does
  not weaken the headlines: they are stated with Aeneas's total-correctness triple `⦃ ⦄`
  (`WP.spec`), for which divergence and failure are both `False`. The partial triple `⦄div` is used
  nowhere in `Refines`, `Spec`, `Bridge`, `Recomp` or `lean-isa`. So each headline proves, in the
  model, that the Rust returns and does not panic.
- **Aeneas standard-library models.** These are Lean definitions, not axioms, so AxiomCheck cannot
  see them. Used by Generated: `Vec` (new, push, len, index, insert, resize, extend_from_slice,
  from_elem), slices, wrapping/saturating/rotate arithmetic, `Clone`/`PartialEq`, `mem::replace`,
  `to_vec`/`into_vec`. Two gaps between model and Rust:
  - `Vec` is a list of length at most `Usize.max`. Real Rust limits a `Vec` to `isize::MAX` bytes
    and **aborts on allocation failure**. Every capacity hypothesis above is stated against the
    model's limit, which no machine reaches. "Does not panic" therefore means "does not panic for
    a reason the model has": out-of-memory is outside every theorem. The recompiler allocates
    4 GiB + 1 MiB per PVM invocation.
  - Stack depth is not modelled. README discusses this.
- **Opaque constants.** `Usize`'s width is `System.Platform.numBits`, opaque in Lean core. This
  is where `h64` comes from (§4). No other opaque constant is in the theorems' cone that I found.
- **External crates.** The proved crates depend only on workspace crates. `libc` is used only by
  `jam-recomp-native`; `blake2` only by `jam-difftest`. No `unsafe` in the proved crates.

### 2.3 The specification side

- **jam-lean's fidelity to Gray Paper v0.8.1.** Trusted entirely. jam-lean at `de9fc64` has no
  axioms or `sorry`, but nothing here checks it against the paper beyond the test vectors.
- **jam-lean's readings of the cryptography.** `JAM.cryptoFor srs dom` fixes: the "vectors"
  reading of the ring-VRF draft, ZIP-215 for Ed25519, and a ring domain sized by the validator
  count. These are choices where the paper and the cited drafts leave room.
- **`ringDomainOf`** is defined in this repository (`lean/Spec/BlockImportClosed.lean`).
  `cryptoFor_full` shows it gives jam-lean's own `crypto` at full parameters. For tiny and fuzz it
  is this repo's choice (512).
- **Cryptographic security is not used and not claimed.** The theorems say the Rust computes the
  same accept/reject function as jam-lean. They do not say signatures are unforgeable. The one
  place a security property is leaned on is informal: `AcctCap`'s justification (§1.3).
- **The SRS bytes.** `srs_parse_spec` proves the parser. That the bytes parsed are the published
  Zcash SRS is the operator's job.
- **Error correspondence.** `blockErrorOf` maps `Internal` to nothing and `Lifts` excludes it, so
  the theorems prove `Internal` is unreachable under the hypotheses.

### 2.4 Platform (A only)

Trusted with no Lean statement: `mmap`, `mprotect` (W^X), `munmap`, the instruction-cache flush,
no signals or other threads disturbing the call, native-stack disjointness, CPU conformance to
LNSym, the `call`/`install`/`ExecBuf` glue, and that reads by native code stay inside mapped
memory (writes are proved confined; reads are not). Proved words equal rustc's output only for the
proof build profile; which profile a node would ship is not stated.

One further item for the owner of that crate (sub-audit; I confirmed the code lines, not the
consequence): `NativeRuntime::call` obtains the buffers' addresses with `as_ptr()` and native code
then writes through them (`crates/jam-recomp-native/src/lib.rs:222-226`). `as_mut_ptr()` is the
call that permits writes.

## 3. Bridges against the bridge rules

All 50-odd bridge functions in the closure of the statements were read. Each is field-by-field or
constructor-by-constructor; integers go through `.val`; no clamping, truncation, sorting,
defaulting or wildcard match was found. `stateOf` assigns all 27 `JAM.State` fields from Rust
data, and `paramsOf` all 29 `JAM.Params` fields. Each has an injectivity lemma except as listed.

Shortfalls:

| # | Shortfall | Rule broken | Severity |
|---|---|---|---|
| B1 | (Fixed for W on `claude/block-import-trace-sorted`, §5.1.) The returned `ImportTrace` is read through `hashSet`/`hashDict`. `importTrace_injective_of_sorted` needs `ReportSorted` of its reports, and no headline states that for the returned trace. The fact is proved internally (`StageInv.lean:40`) but not exported. (Prior audit M5.) | `ofList` only under the invariant | medium |
| B2 | Ch exports neither `StateInvR` of the final state nor sortedness of the traces. Both outputs are read through `ofList`. | same | medium |
| B3 | `SrsRepr` (`Refines/JamRing/Srs.lean:18`) plays the role of a bridge but is a relation involving Montgomery reduction, lives outside `Bridge/`, and has no lemma that it relates each Rust SRS to at most one jam-lean SRS. Mathematically it does; unproved. | logic-free; proved injective | medium |
| B4 | `StateInvR.rho` (`RhoInv`) contains a capacity bound (report encoding fits `usize`) as well as the order invariant. The injectivity proof ignores it. It is a capacity hypothesis filed under a representation invariant. | invariant should be the ordering only | low |
| B5 | No constructor or decoder establishes `StateInvR` for a whole `State` (§1.2). | type invariants need constructor proofs | medium |
| B6 | `extrinsicOf` has no injectivity lemma of its own (covered inside `blockOf_injective`). `Lifts` has none (it is a relation). | naming/coverage | low |
| B7 | `headerMsg` is a table of eight strings copied from jam-lean. Injective and nothing computed; a jam-lean wording change breaks the proof, so it cannot drift silently. | none; noted | low |
| B8 | Two parallel bridges for blocks (`Bridge.block` and `Bridge.Block.blockOf`), and five copies of the 32-octet reading. Related by `rfl` lemmas where used. | none; maintenance | low |

### 3.1 Size of the bridge layer, and whether to generate it

Counts are from a script over `lean/Bridge/*.lean` on main (32 files, 3164 lines, which includes
PVM and recompiler bridges the interpreter headlines do not use). They are approximate.

| Kind | Declarations | Lines |
|---|---|---|
| Definitions (bridge functions, plus the invariant predicates they are injective under) | about 170 | about 770 |
| Injectivity lemmas | about 135 | about 1000 |
| Other lemmas | about 50 | about 200 |

- **What a reader must review** is the definitions, not the proofs: about 770 lines, of which the
  block-import statements reach roughly 55 functions and 20 invariant predicates. The injectivity
  proofs are checked by the kernel and by AxiomCheck; a reader needs only their statements.
- **Mechanical versus judgement.** Of the roughly 55 functions in the headlines' closure:
  - about 45 are mechanical: structure field-by-field, enum constructor-by-constructor, or a scalar
    or byte-array reading;
  - about 8 read through `ofList` under an order invariant (`sortedMap`, `sortedSet`, `hashSet`,
    `hashDict`, and the account, disputes and recent-block bridges built on them). These need
    judgement: which invariant, and where it is established;
  - 2 involve a choice of representation: `headerMsg` (a string table) and `blockErrorOf`
    (`Internal ↦ none`);
  - `SrsRepr` and `Lifts` are relations, outside the mechanical pattern entirely.
- **Would a generator or `deriving` handler help?** Somewhat, and less than the line count
  suggests.
  - It would remove about 1000 lines of injectivity proofs from maintenance, and stop a class of
    slips (a forgotten field, a swapped pair of same-typed fields is *not* caught by injectivity,
    but a dropped field is).
  - It would not cut the review that matters. A reviewer still has to check that Rust field `x`
    maps to jam-lean field `y`; that pairing is the content of the claim, and the generator would
    need it as input (names differ between the two sides, and several Rust structs split or merge
    jam-lean fields, e.g. `recent_history` and `belt` into `recent`).
  - The judgement cases, which are where all eight shortfalls above sit, would stay hand-written.
  - It adds meta code to the trusted tooling unless its output is committed and checked like
    Generated code.
  - A cheaper step with most of the benefit: a small `deriving`-style tactic for the injectivity
    *proofs* only (definitions stay hand-written and visible), and merging the duplicate bridges
    (B8). Days, not weeks.
- **View.** Not worth a full generator now. The risk in the bridge layer is concentrated in a
  dozen non-mechanical places, and the mechanical part is small enough to read in an hour or two.

## 4. What could be removed, and at what cost

Costs are rough. "Adam" marks a change to what a theorem assumes.

| Item | How | Cost | Recommendation |
|---|---|---|---|
| `h64` | See below. | hours for the guard | Keep as a stated hypothesis; add the guard. |
| `AcctCap` | (a) Replace by the capacity fact it is used for (`AllRounds EntriesFit`), which is physically true. Or (b) state collision-freedom of state keys explicitly and prove `FootprintInv` from it. | (a) hours to days; (b) days to a week | Do (a) or (b); at minimum relabel. Adam. |
| `BlockAccOK` (1) `AccGasBound` | Weaken to the bound the uses need (about 2^36), or derive from a bound on always-accumulate gas placed in `StateInv`. | days | Do before announcing, or state the failure mode. Adam. |
| `BlockAccOK` (2) `BlockRoom` | Not removable: the paper is undefined there. | — | Keep; fix the label. |
| `BlockAccOK` (3), (4), `SerialFits`, `hfit`, `hlen` | Derive from `StateInv.lengths` + `h64` where possible (about half of `SerialFits`). The rest needs size invariants on account blobs and statistics. | days to a week | Low value. Update the README row instead. |
| `hfitA` (ancestor headers) | Have the Rust take ancestor hashes, not headers. Also removes re-hashing every ancestor on every import. | days; changes the Rust signature | Worth doing; Adam. |
| `hs`, `hI` for a real start state | A proved Rust checker for `StateInvR` and `checkStateInv`, or a kernel-checked genesis state. Restate S2/S3 without the slot index, or document the restriction. | days to a week | High value for the claim. |
| `hsort`, `hu`, `hgfit`, `hxparts` | Already removed in D. State Ch over decoded bytes too. | days | Do for Ch. |
| `hE` | Fold into `ParamsOK`. | hours | Optional. |
| B1, B2 | Export `ReportSorted` of the trace, and `StateInvR` of the final chain state, in the conclusions. The facts are already proved. | hours to a day | Do. Strengthens conclusions only. |
| B3 | Move `SrsRepr` to `Bridge/`, prove right-uniqueness. | hours to a day | Do. |
| `NativeRuntime'` over all modules | Add `compile blob = ok m` as a premise. | hours to a day | Do. Adam. |
| Runtime glue, trampoline composition | One theorem composing `tramp_enter`, the simulation and `tramp_return`. | 3–7 days | After the above. |
| Reads by native code confined | Add a read footprint to `Segment` and the templates. | 1–3 weeks | Later. |
| LNSym fork additions | Upstream them or test each against hardware. | days | Before a binary-level claim. |
| Allocation failure, stack, OS, CPU, rustc, Charon, Aeneas | Not removable here. | — | State them. |
| No accepting witness under real crypto; empty-SRS witness | A kernel-checked accepting block is likely too heavy. The R4 run (PR #204, not on main) is test evidence, and its `tiny081` parameters have no `ParamsOK` theorem. | — | Say "witnessed on the reject path; accept path tested". |

### `h64`

- **Why it is needed.** The PVM has a 2^32-byte address space and the code indexes it with
  `usize`; several capacity facts (`stateCap_of_inv`, `knownFits_of_inv`, `belt_lt_of_inv`) and the
  recompiler's 4 GiB buffer need 2^32 to fit. It appears at 185 hypothesis sites in 49 files.
- **Why it cannot be proved.** Aeneas defines `Usize`'s width as `System.Platform.numBits`, which
  Lean's kernel knows only as "32 or 64". So `h64` can be neither proved nor refuted. Note what it
  literally says: it is about the platform constant of *the Lean model*, standing in for the Rust
  compilation target.
- **Is it too strong?** No. Given "32 or 64" it is exactly "64".
- **Options.**
  1. Keep it, and add a compile-time check in the Rust (`#[cfg(not(target_pointer_width = "64"))]
     compile_error!`). None exists today. Hours. The hypothesis then matches something the
     compiler enforces. **Recommended.**
  2. An Aeneas flag or fork fixing `Usize` at 64 bits. Days to weeks, and it moves the assumption
     from a visible hypothesis into the trusted tool. Not recommended.
  3. An axiom or `native_decide`. Forbidden by the project rules, rightly.

## 5. Where README and code disagree (code is the authority)

| README (main) | Code |
|---|---|
| `BlockAccOK` row and `Discharge.lean` docstring: clause (2) keeps every round's balance total below 2^64 | Clause (2) is `BlockRoom` (service-id room). The balance bound is derived from conservation and `StateInv.balance`. |
| `AcctCap` presented as trusted crypto (no state-key collision) | The hypothesis is `FootprintInv` at every round; no collision statement exists. |
| `SerialFits` row: no length invariants exist yet | `StateInv.lengths` (L1–L8) has landed. |
| Trusted-base prose (around lines 289–298): theorems assume `HashRefines`; the `blake2` crate is trusted | The headlines use proved hash instances; `blake2` is a `jam-difftest` dependency only. (Prior audit M6.) |
| Line 27: "Not proved: … that block import preserves `StateInvR`" | W and D export it; README's own preconditions table says so. |
| "Not proved" list | Omits: allocation failure, starting state, 32-bit targets, the chain loop being Lean, trace sortedness. (Prior audit M7.) |
| R4 evidence cited | PR #204 is an open draft; not on main. (Prior audit M4.) |

### 5.1 What `claude/block-import-trace-sorted` changes (at `35454af`, not on main)

Fixed there:

- **B1 for W.** New `Refines.JamBlock.TraceSorted.import_block_trace_sorted` and
  `import_block_lift_injective`: on `Ok`, the returned trace's reports are sorted, and jam-lean's
  result determines the Rust result among invariant-carrying values. Stated for the wrapper only;
  C, D and the chain theorems (B2) have no such corollary. I read the statements in the README row
  and the theorem list, not the proofs, and did not build the branch.
- The trusted-base paragraph (prior audit M6): now says cryptography is not trusted on the
  block-import path and `blake2` is test-only.
- The chain row now says the loop is a Lean model of a caller, not Rust (prior audit M1).
- The `hI` row now says "assumed of the start state; preservation proved", and that the #204 check
  is testing.
- The `hBA` row now states the permanent-failure mode of the gas clause.
- The headline row adds the ARM64 sentence, which says plainly that `_model` shows `hrt` is
  satisfiable and does not prove the real runtime meets it.

Still wrong or missing on the branch:

- `BlockAccOK` clause (2) is still described as a balance bound, in README and in the
  `Discharge.lean` docstring.
- The new headline text says "No cryptographic hypothesis … Collision resistance is a security
  property … the `hAC` row's discharge rests on it." This sharpens the problem in §1.3: `hAC` is
  not discharged by anything, and collision resistance appears nowhere in Lean. The accurate
  wording is "`hAC` is assumed; we believe it holds unless state keys collide".
- The stale `SerialFits` row and the stale line-27 "Not proved" text are unchanged.
- Nothing there addresses the `NativeRuntime'` quantifier (§1.6).

`claude/decoder-negative-tests` (at `e20a7f4`) adds Rust tests to `jam-codec` only. It does not
change any hypothesis discussed here.

Smaller: `Bridge/JamAccumulation.lean:16` says no theorem uses those bridges (stale); Rust sources
cite `docs/recompiler-runtime.md`, which does not exist; `docs/spike-binary.md:366` names a
hypothesis that no longer exists.

## 6. An honest statement of the claim

> For the Rust function `import_block` in `jam-rs-verified`, as translated to Lean by Charon and
> Aeneas, we have a machine-checked proof that, on a 64-bit target, for any protocol parameters
> meeting nine stated bounds, any starting state meeting a stated list of well-formedness and size
> conditions, and any block, the function terminates without panicking and returns exactly what
> jam-lean's `importBlockWith` returns for the same inputs: the same new state and trace, or the
> same error. jam-lean is a Lean model of Gray Paper v0.8.1 with the cryptography implemented
> in Lean. The proof uses only Lean's three standard axioms. It additionally assumes, per block,
> that accumulation's gas budget is below 2^32, that the service-id space is not nearly full, that
> account item counts are consistent, and that encodings fit in memory. It trusts: the Lean kernel;
> rustc and LLVM; Charon and Aeneas, including Aeneas's hand-written models of `Vec` and slices,
> which do not model running out of memory or stack; that jam-lean matches the Gray Paper,
> including its reading of the ring-VRF and Ed25519 rules; and that the SRS file is the published
> one. It does not show that a real genesis or synced state meets the starting conditions, does not
> cover a 32-bit build, and says nothing about cryptographic security, performance, networking or
> storage. The satisfiability witnesses are small and exercise rejection; acceptance of real
> blocks is tested, not kernel-checked. A separate theorem extends this to the ARM64 recompiler
> relative to a model of ARM64 (a fork of LNSym) and a trusted contract for the small unverified
> runtime that maps and calls the generated code.

Before using it, two things in it should be made true or reworded: "account item counts are
consistent" (`AcctCap`, §1.3) and the ARM64 sentence (§1.6). The axiom sentence holds on `bbca0c0`
per CI; re-confirm it on whichever commit is announced.
