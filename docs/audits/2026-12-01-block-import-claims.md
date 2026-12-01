# Block-import claims audit (independent, read-only)

_Audit date: 2026-12-01. Requested by the parent session; run by a child that wrote none of the
audited code. Read-only: no theorem, proof, bridge or README text was changed. The fixes are decided
afterwards._

**Question.** If this README were published today, would any sentence overstate what the Lean proves
about block import?

**Answer.** No headline statement is false or vacuous as stated: there is **no MAJOR finding**. The
README and the claims draft describe the `Lifts` conclusion exactly. There are **9 MINOR findings**
(under-documented or misleading sentences) and **4 NITs**. The ones most worth fixing before a public
claim are M1 (the chain loop is a Lean function, not Rust), M4 (the README leans on trace evidence
that is not on main) and M7 (the "not proved" list is incomplete).

## Scope

- **main** @ `f3340ea1` (block-import assembly, #199):
  - `Refines.JamBlock.Wrapper.import_block_spec_interp` (`lean/Refines/JamBlock/Wrapper.lean:94`);
  - `Refines.JamBlock.ChainWrapper.import_chain_spec_interp` (`lean/Refines/JamBlock/ChainWrapper.lean:91`);
  - `Recomp.Arm64.import_block_wrapper_spec` (`lean-isa/RecompArm64/BlockImport.lean:134`);
  - the witnesses `Wrapper.import_block_spec_witness` (`Wrapper.lean:143`),
    `Witness.import_chain_wrapper_witness` (`ChainWrapper.lean:139`),
    `Witness.import_block_with_spec_witness_accepting` (`Witness.lean:457`).
- **#207** `claude/block-import-decoded` @ `7192a231`:
  `Refines.JamBlock.Decoded.import_block_spec_decoded` (`lean/Refines/JamBlock/Decoded.lean:122`) and
  `witness_decoded`.
- **#204** `claude/block-import-r4`: read for context only (its PR body).
- **#208** `claude/acc-seq-loop` @ `55d5fce1` (added by the parent during the audit): section 7.
- Docs: `README.md` rows 30–31 and the preconditions table (lines 93–170), the prose at 285–324,
  `docs/block-import-claims-draft.md`.

## Method and limits

- I read the theorem statements, the definitions they mention (`Lifts`, `blockErrorOf`, `stateOf`,
  `StateInvR`, `blockOf`, `BlockSorted`, `importTrace`, `paramsOf`, `BlockAccOK`, `AcctCap`,
  `AccGasBound`, `runChain`, `ChainOKG`, `WBlockOK`, `WStepOK`, `importChainWith`, `ringDomainOf`) and
  the Rust `import_block` (`crates/jam-block/src/import.rs:680`), then compared them with the docs.
- **Nothing was built.** The container had no Lean packages, so I did not run `#print axioms`. I
  relied on CI: `AxiomCheck` passed in both `lean/` and `lean-isa/` on #199's head `4f6e434b`. On
  main's merge commit `f3340ea1` and on #207's head the Lean jobs were still running when I looked.
- **jam-lean was not read** (this session's access is this repository only). So I did not check
  `JAM.importBlockWith`, `JAM.Chain`, `JAM.cryptoFor` or the parameter sets against the Gray Paper;
  jam-lean's own audit covers that link. Where I say what a jam-lean definition is, I am going by how
  this repository uses it.
- Proof internals were read only where a claim depends on them.
- No other JAM implementation was consulted.

Severity: **MAJOR** = a claim is false or vacuous as stated; **MINOR** = misleading or
under-documented; **NIT**.

## 1. Statement against claim

**`Lifts`** (`lean/Bridge/JamBlockError.lean:60`): for a Rust result `r` and jam-lean's result `e`,

- `r = Ok a` requires `e = .ok (f a)`;
- `r = Err x` requires some `y` with `blockErrorOf x = some y` and `e = .error y`.

`blockErrorOf` maps `Internal` to `none` (`:36`), so `Lifts` never holds of `Err Internal`. The
theorems are Aeneas triples `prog ⦃ p => … ⦄`, which hold only when the program returns a value. So
each headline says: the translated Rust terminates, does not panic, and its result is jam-lean's in
both directions (Rust `Ok` exactly when jam-lean accepts; Rust `Err` exactly when jam-lean rejects,
with the same error).

README row 30 ("returns, without panicking, … through `Bridge.Block.Lifts` (σ′ and the import trace
on success, the same `BlockError` on failure, never `Internal`), and on success σ′ keeps
`StateInvR`") and the claims draft (lines 9–12) match this. "Returns" covers termination; the docs
never say "terminates" in so many words for the block headline (NIT N4).

Per headline:

| Theorem | Does the description match the statement? |
|---|---|
| `Wrapper.import_block_spec_interp` | Yes. Interpreter and page memory instances fixed; crypto fixed inside the Rust `import_block`; the target is `JAM.importBlockWith (paramsOf rp) (cryptoFor srs (ringDomainOf (paramsOf rp))) chain (stateOf s) (blockOf b)`. 14 hypotheses, all in the README (see M2 for where). |
| `ChainWrapper.import_chain_spec_interp` | The conclusion matches. The description of *what runs* does not say the loop is a Lean function (M1), and the row's prose omits `hE` and `hlen` (M3). |
| `Recomp.Arm64.import_block_wrapper_spec` | Yes: the block headline's hypotheses plus `hrt : NativeRuntime' target rtI`, same conclusion, on the recompiler's `Invoke` instance. README row 30 and the claims draft both say LNSym and `hrt` are trusted. |
| `Decoded.import_block_spec_decoded` (#207) | The hypothesis list is described accurately. The heading "from the received octets" says more than the statement (M9). |

### M1 (MINOR). The chain theorem's loop is a Lean definition, not Rust

`README.md:31`; `lean/Refines/JamBlock/Chain.lean:29` (`runChain`); `ChainWrapper.lean:24`
(`importChain`).

`importChain` is `runChain (fun inv anc s b => import.import_block …) id`. `runChain` is written by
hand in Lean. It is not Aeneas output, and the crate has no chain function
(`crates/jam-block/src/import.rs` exports `import_block` and `import_block_with` only). The README
says "the Rust wrapper `import_block` … called block by block (`importChain`, an instance of
`Chain.runChain`: `&mut inv` threaded, ancestors grown by each imported header, stopping at the first
`Err`)". A reader will take the loop to be Rust.

What is proved is: *if* a caller threads the state, appends each imported header and stops at the
first error, exactly as `runChain` does, the results are jam-lean's fold. The caller itself is
unverified. `hlen` is a hypothesis only because `runChain` is defined to panic on an over-long list
(`Chain.lean:46`).

### M3 (MINOR). The chain row and the claims draft omit `hE` and `hlen`

`README.md:31` lists the per-block hypotheses and what carries forward, but not `hE : 0 < E`
(`ChainWrapper.lean:94`) or `hlen` (`:99`), nor `hSrs`, `h64`, `hP`. `hE` and `hlen` are in the
preconditions table (`README.md:170`, `:129`); row 129's "Carried by" names `import_chain_spec_interp`
without saying which of the two (`Chain.` or `ChainWrapper.`). The claims draft's hypothesis table
(`docs/block-import-claims-draft.md:67–82`) has no row for `hE`, `hlen` or the per-block
`WChainOK`/`hser`, although line 18 names the chain headline.

### M9 (MINOR, #207). "From the received octets" overstates the decoded corollary

`lean/Refines/JamBlock/Decoded.lean:122` (branch `claude/block-import-decoded`).

The statement assumes `hd : jam_codec.decode_block bs e c = ok (some b)` and concludes about
`blockOf b`. It does not say:

- that `blockOf b` is what jam-lean's decoder reads from `bs` (that is `decode_block_spec`, which is
  not composed into this statement);
- anything when the decoder returns `none`. That includes the documented `CoresFit` divergence
  (`README.md` jam-codec row): for a core index of 2^16 or more the Rust decoder rejects, while
  jam-lean decodes and then rejects with some block error. No theorem relates the two rejections;
- anything about a Rust function that decodes and then imports. None exists; the composition is in
  the theorem's hypotheses.

The ancestors' `hfitA` and `hser` remain. The README text on the branch lists the hypotheses
correctly; the fix is wording ("for a block the Rust decoder returned").

## 2. Hypotheses

### Listed, with discharge status?

Every hypothesis of the four headlines has a row in the README preconditions table. Two
presentation problems:

### M2 (MINOR). Row 30 points to "rows marked *wrapper*", which covers 9 of 14 hypotheses

`README.md:30`. The rows marked *wrapper* are `StateInvR`, `hxparts`, `hgfit`, `hSrs`, `hP`, `hI`,
`hBA`, `hAC` and `SerialFits`. The other five are in rows not marked, whose "Carried by" column does
not name the headline:

| Hypothesis | Row | "Carried by" names |
|---|---|---|
| `hanc` | `README.md:112` | `guarantees_stage_spec` ("later `import_block_with_spec`") |
| `hfit` | `:101` | `header_hash_spec`, `ancestry_known` |
| `hsort` (`BlockSorted`) | `:109` | `blockOf_injective`, `collect_inputs_spec`, "the stage theorems" |
| `hu` | `:105` | `seal_stage_spec` |
| `h64` | `:119` | `after_guarantees_spec` |

The claims draft's table does list all 14.

### Jointly satisfiable? Are the witnesses witnesses for the theorems as stated?

Yes, with the caveats the docs already give.

- `Wrapper.import_block_spec_witness` applies `import_block_spec_interp` itself, at `s0`, `b0`, tiny
  parameters and the empty SRS. Every hypothesis except `h64` is discharged by a named lemma.
  `h64` cannot be discharged in Lean because Aeneas keeps `usize`'s width abstract; the docs say so.
- `import_chain_wrapper_witness` applies `import_chain_spec_interp` to the one-block chain `[b0]`.
- `witness_decoded` (#207) applies `import_block_spec_decoded` to octets the Rust decoder is proved to
  accept (`witness_decode`).
- Under the real crypto these are **reject-path** witnesses: `BlockAccOK` and `AcctCap` are
  implications from `throughGuarantees … = .ok p`, which is false there. The lemmas `witness_hBA` and
  `witness_hAC` are in fact proved for every crypto, including the accepting model crypto `cA`, but
  only because the block has no reports and the state no accounts. README row 30 says all of this
  ("reject path only … hold only trivially … accumulation not exercised").
- The only accepting instance, `import_block_with_spec_witness_accepting`, is for `import_block_with`
  under a model crypto, as documented.

So the hypothesis set is consistent, but no witness shows it is consistent with a block that
accumulates anything, or with the real crypto accepting. The docs say this. See M4 for what is
offered in its place.

### M4 (MINOR). The README relies on R4 trace evidence that is not on main

`README.md:30` ("the R4 trace evidence (real v0.8.1 blocks through `import_block`, tests) stands in
for it"), `README.md:126` (`BlockAccOK`: "checked on the test vectors only"),
`docs/block-import-claims-draft.md:78` ("R4 checks (1)–(2)"), `:106`.

R4 is PR #204: open, a draft, not merged. Its test is `#[ignore]`, is not run by CI, and needs
vectors that are not pinned or fetched. From #204's own Claims section:

- `BlockAccOK`, `AcctCap`, `SerialFits`, `hxparts` and `hgfit` "are not checked as stated
  predicates". Two quantities were measured (the gas `g` and the total balance); conjuncts (3) and
  (4) of `BlockAccOK` were not looked at;
- it compares the Rust state root with the trace's post-root, not with jam-lean;
- the traces contain no invalid block, so the reject path is not exercised;
- only one parameter set is used, `tiny081` (`Params.tiny` with G_A = 10M and G_I = 50M). No
  `ParamsOK` theorem exists for it (`paramsOK_full`, `paramsOK_tiny`, `paramsOK_fuzz` only).

Also from #204: the largest total balance observed is 2^64 − 1, exactly at `BalanceBound`'s limit.

A reader of the published README cannot find or run the evidence it cites, and "checked on the test
vectors" is stronger than what #204 says it did.

### Does any hypothesis make the conclusion trivial or assume part of it?

No.

- `BlockAccOK` (`Discharge.lean:156`), `AcctCap` (`:169`) and the chain's `WChainOK` are stated about
  jam-lean's run only (`throughGuarantees`, `accPrep`, `accumulate`, `importChainWith` on a prefix).
  None mentions the Rust result.
- The chain's per-block `hser` quantifies over Rust states with `StateInvR` that bridge to jam-lean's
  intermediate state (`ChainWrapper.lean:43`). That is a capacity condition on a state, not an
  assumption about what the Rust returned.
- `hanc` only names jam-lean's `chain`. `hSrs` relates the two SRS values.
- The crypto and Ψ_M refinements are discharged inside the headline, not assumed.

### Honesty of the accepted assumptions

`h64`, the physical-capacity group and `BlockAccOK` are described as what they are, with two points
to add:

### M8 (MINOR). `BlockAccOK`'s gas conjunct is a property of the state, and can fail for good

`lean/Refines/JamAccumulate/Stf.lean:1803`: `AccGasBound` is
`g = max(G_T, G_A·C + Σ χ_Z) < 2^32`. The docs call `BlockAccOK` "assumed, per block", which is
accurate. But `g` depends on the state's χ_Z, not on the block's contents. At full parameters
G_A·C is about 3.41 × 10^9, so the bound fails once the always-accumulate gas sums to about
8.8 × 10^8 or more, which a single `bless` call can set. From then on it fails for every later
block, and the theorems say nothing more about that chain. The README should say so in a sentence.

**"Physical" means "fits a `usize`", not "fits in memory".** The capacity hypotheses bound sizes by
`usize::MAX`. The claims draft's category text ("a size fits in memory or a machine word; no real
input comes near the bound") is true of the bound, but a real node runs out of memory long before.
See M7(b).

**`hI : StateInv`** is labelled "proved invariant" in the claims draft (`:69`). For the block
theorem it is an assumption about the starting state. Preservation is proved, under `hE`,
`BlockAccOK` and `AcctCap`. That it holds of a real genesis or loaded state is not proved (only for
the synthetic `stateInv_minimal` and `s0`), and `README.md:44` says GP-valid states with a large ψ
or belt at a small τ fail it. See M7(c).

## 3. Bridges

All block-level bridges are logic-free and lossless, and each has an injectivity lemma.

| Bridge | File | Finding |
|---|---|---|
| `stateOf` | `lean/Bridge/JamBlockState.lean:62` | Field by field, 27 jam-lean fields; numbers through `.val`. `stateOf_injective` under `StateInvR`. ξ is read through `hashSet` (an `ofList` read) only under `HashSetSorted`, which `StateInvR.accumulated` carries: the permitted exception. Preservation of `StateInvR` is the headline's second conjunct. |
| `blockOf` | `lean/Bridge/JamBlockType.lean:34` | Field by field. `blockOf_injective` under `BlockSorted`, which is the headline's `hsort` (discharged by the decoder in #207). |
| `blockErrorOf` | `lean/Bridge/JamBlockError.lean:28` | Constructor by constructor; injective outright; `Internal ↦ none`. |
| `headerMsg` | `lean/Bridge/JamBlock.lean:23` | Eight distinct literals; injective. |
| `paramsOf` | `lean/Bridge/JamWork.lean:20` | 29 fields through `.val`; injective. |
| `importTrace` | `lean/Bridge/JamBlock.lean:38` | Field by field, but see M5. |

### M5 (MINOR). The returned trace is not shown to be in the bridge's injective range

`lean/Bridge/JamBlock.lean:44`; `Wrapper.lean:116–119`.

`importTrace` is injective only on traces whose reports carry `ReportSorted`
(`importTrace_injective_of_sorted`). No headline proves the Rust trace it returns has that property:
the postcondition is `StateInvR` of the state only. So "the same import trace" is an equality through
a bridge that is not shown injective on the output. Two different Rust traces (differing in the order
or duplication inside a report's sets) would satisfy the same conclusion. The available reports come
from ρ, which satisfies `RhoInv`, so the missing postcondition is very likely provable; it is just
not stated.

The state side does not have this gap (`StateInvR st.1` plus `stateOf_injective`), nor does the error
side.

## 4. Spec layer

The headline proof chain uses jam-lean through `Spec.BlockImport*` and the component `Spec` files.
Inside `lean/Refines/JamBlock/` I found jam-lean definitions unfolded only here (NIT N3):

- `Witness.lean:188, 202, 212`: `JAM.Header.encodeUnsigned`, `JAM.encodeEpochMark`,
  `JAM.Header.encode`, `JAM.Extrinsic.encode`, to compute the witness's encoding lengths;
- `Witness.lean:313, 323` and `StagesPost.lean:133`: `JAM.State.partialState` (a projection).

A jam-lean refactor of those encoders would break the witness file, not the theorems. The other
`JAM.` names in `simp` sets are constructor injectivity lemmas (`….mk.injEq`), which is not
unfolding.

## 5. Trusted base

For the interpreter headline the README's list is complete as far as Lean is concerned: rustc/LLVM,
Charon, Aeneas and its standard-library models, the Lean kernel, jam-lean as the model, the SRS bytes
(`hSrs`). For the ARM64 variant it adds LNSym's model and the runtime contract `hrt`, both stated.

- **Axioms.** `AxiomCheck` enumerates every theorem under `Refines/`, `Spec/`, `Bridge/`, `Recomp/`
  (and `RecompArm64/`, `BinarySpike/` in `lean-isa/`) and allows only `propext`, `Classical.choice`,
  `Quot.sound`. It passed on #199's head. I found no `axiom`, `opaque`, `sorry`, `admit` or
  `native_decide` in the block-import files. The witnesses use `decide +kernel`, which is kernel
  evaluation and adds no axiom. Not re-run by me (see Method).
- **Not in the list, and should be** (details under M7): the caller of `import_block`, including the
  chain loop (M1) and whatever builds the `State` and the ancestor slice; memory exhaustion; stack
  depth is in the README's prose but not next to the headline.

### M6 (MINOR). Two README paragraphs are stale against the headline

- `README.md:285–294` ("What is proved and what is trusted"): "So is cryptography: … the theorems
  assume the implementation computes jam-lean's function (`Bridge.HashRefines`). The implementation
  used in tests and the differential test, the `blake2` crate, is trusted and tested". The block
  headline assumes no crypto refinement and uses the proved primitives. As written, this paragraph
  understates the headline and contradicts row 30.
- `README.md:318–324` ("Stack exhaustion is not covered"): "A fix that makes `run` iterative … is
  planned in a separate PR". That landed as #203; `README.md:299–302` already says so.

## 6. What is not proved

Confirmed as stated somewhere in the README: the security of the cryptography; the SRS bytes;
`AcctCap`; `BlockAccOK`; the physical bounds; jam-lean against the Gray Paper (`README.md:292–294`);
jam-lean's unbounded `Chain` ancestors and fork choice (row 31); the reject-path-only real-crypto
witnesses (row 30); stack depth (prose, `README.md:296–311`); LNSym and `hrt` for ARM64.

### M7 (MINOR). The "not proved" lists next to the headline are incomplete

`README.md:30` ("**Not proved:** …") and `docs/block-import-claims-draft.md:109–129` do not mention:

- **(a) Stack use.** It is only in the general prose. It matters for this theorem in particular:
  `acc_seq` is still recursive, and the README's own estimate is about 32 MB of stack in the worst
  case ("a node must run accumulation on a thread with a large stack").
- **(b) Memory exhaustion.** A failed allocation aborts the program. Aeneas does not model it, and
  the capacity hypotheses do not exclude it. The README says nothing about it.
- **(c) The starting state.** That a real genesis or loaded state satisfies `StateInv` and
  `StateInvR` is not proved.
- **(d) 32-bit targets.** `h64` excludes them; worth one line in the list.
- **(e) The caller.** The chain loop (M1), and decoding before import on main (#207 covers the block,
  with M9's limits).
- **(f) The trace's representation** (M5).
- **(g) jam-lean's own audit.** The claims draft does not reference
  `docs/audits/2026-12-01-gp-v0.8.1-block-import.md` in jam-lean for the jam-lean-to-paper link.

## NITs

- **N1 (#207).** The branch's README and claims draft predate main's "Accepted (Adam, 2026-12-01)"
  edits; a two-dot diff against main shows them back at "pending Adam" / "open for Adam's decision".
  Check that the merge keeps main's text.
- **N2.** `README.md:30`: "under the real crypto jam-lean rejects `b0` (its seal is not a real
  signature)" names no theorem. It makes the claim weaker, not stronger, but it is an unproved
  sentence. Only the model-crypto variants have statements (`Witness.lean:405`, `:439`).
- **N3.** The Spec-layer unfoldings listed in section 4.
- **N4.** Row 31 says "**Not proved:** … termination beyond the block-level theorem's". The chain
  theorem does prove that the modelled run returns. The block row never uses the word "terminates".
  One consistent sentence ("returns: no panic, no divergence, in Aeneas's model") would help.

## 7. Addendum: #208 (`acc_seq` as a loop), judged as landing after #207

Scope added by the parent: `claude/acc-seq-loop` @ `55d5fce1`. The README judged here is
main + #207 + #208.

**No finding against #208.**

- **Is `SeqOK`'s new conjunct (3) honestly described?** Yes. The definition
  (`lean/Refines/JamAccumulate/SeqOK.lean`, `SeqOK`) now bounds the three components of
  `Spec.Acc.runOut` (`lean/Spec/JamAccumulate/RunOut.lean`): the yields, gas uses and processed
  transfers of the rounds whose Δ* returns, counted whether or not a later round fails. The README
  preconditions row ("the outputs of the run's completed rounds, `runOut`, fit vectors, including
  those of rounds before a failing round") and the PR's Claims section ("strictly stronger", with
  `runOut_of_ok` showing it implies the old conjunct on a successful run) both say exactly this.
  `runOut` follows `accSeq`'s own recursion (`roundSplit`, `accPar`) and mentions no Rust value.
- **Is it still discharged by `seqOK_of` from the same block limits?** Yes. `seqOK_of`'s statement
  (`lean/Refines/JamAccumulate/SeqCap.lean:79`) is unchanged. The new conjunct is proved from
  `Spec.AccCap.runOut_xfers_le` and `runOut_le`, whose only hypotheses are `tgas t + Σf ≤ g` and
  `|t| + g/575 ≤ K`, both already hypotheses of `seqOK_of`. No new hypothesis enters.
- **Does any statement above `SeqOK` change?** No. `acc_seq_spec`'s statement is textually identical
  on main and on the branch. `Stf.lean`, `StfCap.lean`, everything under `lean/Refines/JamBlock/` and
  `lean-isa/` are untouched by the PR.
- **CI.** The Rust jobs and the `Generated` check passed on `55d5fce1`; the Lean build and axiom
  check were still running when I looked.

**Effect on the findings above.**

- **M6**, second bullet (the stale "a fix … is planned" sentence at `README.md:318–324`): fixed by
  #208. The first bullet (the crypto paragraph at `README.md:285–294`) stands.
- **M7(a)** weakens: with `acc_seq` a loop, no input-controlled recursion remains and the
  large-stack requirement goes away. What stands is that stack use appears only in the general
  prose, not in the "not proved" list beside the headline, and that the evidence is regression tests
  on a 2 MB thread, not a theorem.
- All other findings are unaffected by #208.

## Summary table

| # | Severity | Where | Finding |
|---|---|---|---|
| M1 | MINOR | `README.md:31`, `Chain.lean:29` | The chain loop is a Lean function, not Rust; the README does not say so |
| M2 | MINOR | `README.md:30` | "rows marked *wrapper*" covers 9 of the headline's 14 hypotheses |
| M3 | MINOR | `README.md:31`, claims draft `:67–82` | `hE`, `hlen` missing from the chain row's prose and from the draft's table |
| M4 | MINOR | `README.md:30`, `:126`; claims draft `:78`, `:106` | R4 evidence is cited but is not on main, not in CI, and weaker than described |
| M5 | MINOR | `Bridge/JamBlock.lean:44`, `Wrapper.lean:116` | Returned trace not shown `ReportSorted`, so `importTrace` is not shown injective on it |
| M6 | MINOR | `README.md:285–294`, `:318–324` | Stale trusted-base and stack paragraphs (the second is fixed by #208) |
| M7 | MINOR | `README.md:30`, claims draft `:109–129` | "Not proved" list lacks stack, memory, starting state, 32-bit, caller, trace, jam-lean audit |
| M8 | MINOR | `Stf.lean:1803`, `README.md:126` | `AccGasBound` depends on χ_Z and can fail permanently |
| M9 | MINOR | `Decoded.lean:122` (#207) | "From the received octets" overstates: no link to jam-lean's decoder, nothing on rejection |
| N1–N4 | NIT | see above | #207 docs behind main; one unproved sentence; witness unfolds jam-lean; termination wording |
