# Handoff

State of the project for sessions picking up work. Update it before compacting a session.

## Goal

**Announcement at the Aeneas level (Adam, 2026-12-01).** jam-rs-verified can be announced at the
Aeneas level: block import's Rust proved equal to jam-lean through Aeneas, with the trusted base
stated. This replaces the 2026-11-29 rule that nothing is announced until the binary is proved. The
README's claims are not changed for the announcement until a fresh independent audit has run; the
parent then sequences the README framing. The binary proof (step 2 below) continues afterwards as a
later result.

**Pre-announcement audit done (2026-12-01).** `docs/audits/2026-12-01-pre-announcement.md` (#216): no
blocker. Its should-fix findings S1–S5 and the doc nits (N1, N2, N4, N5, N8, N9) are applied in the
follow-up docs PR, with the announcement text drafted in `docs/announcement-draft.md` for Adam to post.
The SRS file is checked in CI against ark-vrf's published copy (tag v0.1.0, `scripts/check-srs.sh`);
what stays trusted is that ark-vrf's file is the Zcash ceremony's output (no ceremony-side hash of the
extract exists). jam-lean pin `8a129dc` (jam-lean #388): S2/S3 closed at the source, since
`JAM.ringDomainOf` and `JAM.importChainWith` are jam-lean's and the local copies are gone
(`Spec.BlockImportClosed` keeps only `ringDomainOf_eq`); N6 closed (`Params.fuzz` has PR 225's gas
values). Still open, none blocking: N3 (`SrsRepr` has no uniqueness lemma), N7 (no Rust `Params` value shown to bridge to
`Params.full`; an `rpFull` with `paramsOf rpFull = Params.full` by `rfl` would close it).

**Longer-term goal (Adam, 2026-11-29): a block-import binary that is itself proved equal to
jam-lean's `importBlock`**, running PVM code through the proved ARM64 recompiler.

The plan, in order (Adam, 2026-11-29; now the longer-term plan):

1. **Aeneas first.** Prove block import's Rust equal to jam-lean through Aeneas, recompiler
   included. This makes Charon, Aeneas and rustc part of the trusted base for now.
2. **Binary next.** Prove rustc's ARM64 output equal to the Aeneas Lean, function by function,
   using LNSym. Chained with step 1, that gives binary = jam-lean, and removes Charon, Aeneas and
   rustc from the trusted base. A spike comes first, once step 1 is close.
3. **Crypto.** Crypto stays a parameter while building (`importBlockWith c`). Adam's position is
   that it should not stay a parameter in the end, so proved crypto replaces it before any
   announcement.

So that step 2 stays tractable, new Rust follows the cheap rules in `docs/binary-friendly.md`
(adopted, #85).

## What remains for step 1

- **Done on main:** the codec, collections, shuffle, trie/Merkle and erasure coding; the PVM
  interpreter (Ψ, Ψ₁, Ψ_H, Ψ_M); and the recompiler core and encoder.
- **Recompiler (pieces 2a–2d, 4, 5):**
  - ALU, memory, control, and charge/stubs templates, Lean and Rust;
  - the compiler proof (CompileSpec);
  - page-table memory (#72, then the swap into the interpreter);
  - the runtime (piece 4);
  - assembly, then an end-to-end audit.
- **Not started:**
  - the state-transition functions (Safrole, disputes, reports, assurances, preimages, statistics,
    authorisation, history, accumulation);
  - the accumulate host calls (refine and is-authorized run off-chain in guaranteeing, so they are not part of block import);
  - header and block validation;
  - assembling `importBlockWith c`.

## Scope: only what block import needs (Adam, 2026-11-29)

Work only on what `JAM.importBlockWith` (jam-lean `JAM/BlockImport.lean`) reaches.

- **Crypto it needs** (jam-lean `JAM/Crypto.lean`):
  - Ed25519, for disputes, assurances and guarantees;
  - the Bandersnatch VRF, for the seal and the entropy source;
  - the Bandersnatch Ring VRF and its ring root, for tickets and the epoch-change ring root;
  - Blake2b;
  - SHA-512, used inside Ed25519 and the Bandersnatch Thin/Ring VRF (hash-to-curve, challenges). It is taken through a `Sha512` trait while building and proved before any announcement (jam-lean `JAM/Sha512.lean`);
  - Keccak, for history and accumulation outputs;
  - SHAKE128, inside the Ring VRF transcript (taken as a trait while building; the hash child proves it after Keccak).
- **Not needed:**
  - BLS signatures (Beefy only, §18). The BLS12-381 curve and pairing ARE needed, because the Ring VRF verifies through them (jam-lean `JamCrypto/RingVerify.lean`);
  - erasure coding (off-chain; import checks only the shard count, and the done crate is kept);
  - refine and is-authorized (off-chain, in guaranteeing);
  - work-package, segment and audit handling;
  - Beefy.

Before starting a component, check that importBlockWith reaches it.

The recompiler is in scope (Adam, 2026-11-29). Block import runs accumulation's PVM code through the
proved recompiler, on the Aeneas path for now, with the binary path kept in mind.

## Next slots (Adam, 2026-11-29)

As the recompiler children finish, their slots go to these, in this order:

1. Safrole, with the Bandersnatch VRF and ring-VRF crypto. The ring VRF is the long pole, so it
   starts early.
2. Accumulation and its host calls.
3. Reports, guarantees and assurances, with Ed25519.
4. The smaller transitions: disputes, preimages, statistics, authorisation, history.
5. Blake2b and Keccak, then block decoding and header checks.

Revised (Adam, 2026-11-29): the first freed slot takes the ring VRF (item 1), and the second
takes the recompiler runtime (piece 4). After #84, the core child takes the end-to-end ARM64
theorem. Items 2 to 5 follow as slots free up, and the recompiler audit comes before any claim.

## Binary-proof spike moved early (Adam, 2026-11-29)

The next freed slot runs the binary-proof spike, ahead of item 5. Its target is the recompiler
runtime's trusted part: the native memory/exec crate and the entry trampoline, which Aeneas cannot
model. It proves their rustc-compiled ARM64 against the trusted contract via LNSym, and measures
the cost per function and LNSym's coverage of rustc output. Before that, the core child studies how
far the trusted part can shrink (Adam: "minimize further first").

## State as of 2026-11-30 13:30

**Final deliverable** (Adam, 2026-11-29/30): the parametric `import_block_with_spec` over crypto
`c` (entry point: a decoded block), plus a closed corollary `import_block_spec : … =
JAM.importBlock …` using our proved crypto (Ed25519 with the proved SHA-512, the real BsVrf/BsRing
instances, jam-hash Blake2b/Keccak/SHAKE128), with the recompiler (`invokeRefines_recomp_arm64`)
as the headline instance.

**Merge process.** Main is branch-protected (Adam). "native recompiler vs interpreter (arm64)" is a
required check (Adam). "Require branches up to date" is off (Adam), so children merge in parallel:
- each child merges its own PR as soon as every job is green on its head, one PR at a time;
- it reads its notifications just before merging and checks main's CI afterwards;
- if main goes red, everyone holds and the parent names one owner for the fix.

Lesson (13:00): `lean/Generated` records absolute source line numbers, so a PR can pass "lean/Generated
is up to date" on its own head and still fail after a parallel merge touching the same crate's .rs
(#121 + #139 → fixed by #165). Rule: a PR that edits a crate's .rs re-runs `scripts/extract.sh`
against current main just before merging.

**Merged since 05:10:** #115, #126, #135, #136, #139, #140, #143, #146, #156, #157, #161 (PolkaJam
probe), #163 (STF audit), #121, plus the audits (#155 accumulation, #158 crypto).

**Children** (all tagged jam-lean):
- Core (session_01FAPLsbvYSkCQEAkDxa8Kzj): the **chain invariant**, split out of block import.
  - `StateInv` has two parts: `StateInvR` on Rust values and `StateInv params σ` on jam-lean's state.
  - Statement approved. Its parts: S1 ρ, S2 ψ (with audit n1), S3 belt, S4 ω/ξ, S5 StatsBound and S6 accounts; R1–R5 come from the stage specs.
  - `stateInv_preserved`, `check_state_inv`, genesis. #164 holds the S1/S2/S3/S6 lemmas.
  - Handoff: docs/chain-invariant-handoff.md.
- Accumulation: #160 (Ψ_A gas), #162 (conservation: accumulate_total_le, accFits_of_total under
  BlockRoom), #165 (Generated regeneration).
- Block import: #159 (accumulation STF), then the stages PR.
  - It owns the Rust State type and `stateOf`, `import_block_with_spec` (StateInv as the only state hypothesis; it concludes StateInvR s′) and `import_block_spec`.
  - It also covers the STF audit's n5 and π′_S/π′_C fits, and balEq refined to name η′₀ and the newly available reports (BlockRoom only at the actual ones).
  - One combined assembly statement is due.
- Small STFs: #117, #132, #129, #123.
  - The STF-audit follow-up (claude/stf-audit-fixes): M1 (assurances_rhoInv done, disputes_rhoInv), M2 π′_C (guarantees_ok_load, coreStats_fits done, |R| ≤ C proved, no hypothesis), m1, m4 done, m2 and n3.
  - State.serialize.
- Hash: #167 (Header::hash), then Extrinsic (after #117/#123/#129) and #138 (Blake2b sweep, after #159).
- Crypto: #144 → #145 → safrole instances, and m3 (trait unification, unblocked by #139).
- Spike: the jam-lean v0.8.1 vectors work (below), then the adversarial audit of each
  block-import assembly PR as it opens. The LNSym cost estimate for step 2 is done (below).

**Decisions (Adam, 2026-11-30):**
- Entry point: a decoded block.
- F8 / checkId: option (b), named hypotheses IdRoom/RunRoom/BlockRoom, final. GP's check() is
  undefined on a full id range; upstream note v0.8.1-A77.
- Key collisions: option (A), keep jam-lean's merged `entries`. The hypothesis (A′)
  `AllRounds FootprintInv` (`AcctCap`) is final; upstream note A79. It is **undischarged**: no
  collision-resistance statement exists in Lean, so the no-collision argument is informal motivation only.
- AccGasBound: accPrep's g < 2^32 per block (G_A·C + Σχ_Z and G_T), checked by check_state_inv.
  Per-block, not in StateInv (bless can set any χ_Z). It also covers π′_S's accumulation fields via
  `stats_TG_le` (G(s) ≤ g + g·⌊g/575⌋; per-service gas is not ≤ g, since gas circulates through transfers).
- Upstream notes A77 (full id range), A78 (accumulation statistics unbounded vs 𝓔 below 2^64) and A79 added to
  jam-lean docs/upstream-candidates.md (#367). Filing upstream is Adam's call.
- Preimage count: an undischarged physical-capacity precondition (option B). (A′) stays as worded.
- PolkaJam: black-box binary only. The CLI has no offline import, so we report against GP's budgets.

**Decisions by the parent** (logged to Adam):
- `hfresh` on dispatch_debit/changed_modified is discharged by RunInv2.fresh under IdRoom.
- BlockRoom is assumed only at the block's actual η′₀ and newly available reports, not for all.
- No "|R| < 2^32" hypothesis: it is proved from |ρ| = C.
- Rust field widths (bundleLength < 2^32, segmentCount < 2^16) are discharged at the use site.
- The chain invariant is split to the core child; the small-STF PRs merge in any order.

**jam-lean / jam-lean-target (parent: this session too):**
- jam-lean #368: Params.fuzz (jam-fuzzing issue 215).
- jam-lean #369: `JAM.cryptoFor srs dom` (Adam: option C; JAM.crypto = cryptoFor at 2048, unchanged).
- jam-lean-target #62: JAM_FUZZ_SPEC=fuzz, validators 3C, ring domain = domainSize V (512/512/2048), pin bump. Image published.
- **v0.8.1 vectors** (jam-conformance/jam-test-vectors#117, draft):
  - all STF suites, codec/trie/shuffle/erasure and 1000/1000 trace blocks pass, through jam-lean and through jam-lean-target;
  - no model bugs;
  - this needed v0.8.1 test harnesses and Adam's tiny 𝖦_A = 10M / 𝖦_I = 50M.
  - Branch `claude/v081-vectors` (no PR) waits for #117 to merge upstream; jam-rs-verified's jam-vectors pin bump follows in its own PR.
  - 𝖶_A tiny: undetermined by the vectors (left at full's value).
- Drafts for Adam, not posted:
  - davxy questions: tiny 𝖦_A/𝖦_I/𝖶_A in the README chainspec; tiny ring size; fuzz ring size, on issue 215;
  - the "supports 0.8.1" message.
- PR footers: the session's GitHub path rewrites the "🤖 Generated with" line; accepted for #62.

**LNSym step-2 estimate** (spike):
- About 3.5k ARM64 instructions hot today (codec, trie, Blake2b), about 6k with a decoder.
- Gated by an allocator/Vec model (1–2 weeks), the LDUR/STUR LNSym patch (days) and memcpy.
- Then 2–4 agent-weeks, or about 1 with automation.
- Pre-sized buffers (a costly binary-friendly rule) are Adam's call when step 1 is close.

**Remaining for the theorem:**
- the merges above;
- State.serialize;
- the chain invariant (stateInv_preserved, check_state_inv, genesis);
- the assembly (import_block_with_spec and import_block_spec);
- crypto m3;
- the STF-audit follow-ups;
- then the final adversarial audit of the assembly.

## Update 2026-11-30 15:35

- **Main:** green through 674a1de (#167 fixed Generated). Since then #160 (Ψ_A gas, with
  `Spec.Acc.psiA_provisions_le`), #162 (conservation) and #169 (jam-lean pin 224d892 → de9fc64,
  bringing `JAM.cryptoFor` and `Params.fuzz`) have merged. All children were told to merge main and
  rebuild for the new pin.
- **Merge rule added:** a PR that edits a crate's .rs re-runs `scripts/extract.sh` against current main
  just before merging.
- **Assembly statement approved** (block-import child, `docs/assembly-statement-draft.md` on
  `claude/handoff-block-import`), with these changes:
  - R1: the closed theorem uses `JAM.cryptoFor srs (JamCrypto.Ring.domainSize V)` (option C);
  - R2: `paramsOK_fuzz`;
  - R3: a chaining corollary with `stateInv_preserved`, carrying (A′) explicitly;
  - R4: the per-block quantities checked on the v0.8.1 trace blocks;
  - R5: a Claims section listing what isn't proved;
  - an input hypothesis `StateInvR s`, since ReportSorted lives in R3.
  - `BlockAccOK` = AccGasBound ∧ BlockRoom ∧ PreimageCap.
- **Capacity conditions (Q1):**
  - Discharged from block limits (branch `claude/acc-cap`, after #159): RoundOK (1) and (4), GasFit,
    the post-round sums, counts and outputs.
  - Still covered by an approved row or lemma:
    - RoundOK (3): the AcctCap row (undischarged);
    - RoundOK (5): `psiA_provisions_le`;
    - RoundOK (6): **PreimageCap**, stated on the run under Adam's option B.
  - Open: RoundOK (2) `OneOKJ`, to be discharged via LoadOK/W_R at block import.
  - New ParamsOK conjunct: C·(E+1) < 2^32, or derived from 0 < I.
  - New StateInv conjunct (core child): `StateInv.alwaysAccSize`, |χ_Z| ≤ ⌊2^32/12⌋, proved preserved
    via bless's memory read.
- **In flight:**
  - #159 (block-import);
  - #144, then #145 (crypto), then the safrole instances on the new pin;
  - #164 (core), then alwaysAccSize with `stateInv_preserved`;
  - #117, then #132, #129, #123 (small-STF);
  - Extrinsic and #138 (hash; blocked on those).
- **Wind-down:** the accumulation child is done, to be archived once it confirms. Start a fresh audit
  child when the assembly PR opens.

## Update 2026-12-01 (block-import child)

**Step 1 (Aeneas) is in review.** The block-import theorem is written, proved and green, but not
merged: PR #199 (`claude/block-import-fn`) is a draft, "DO NOT MERGE: awaiting Adam".

- **Headline** (`lean/Refines/JamBlock/Wrapper.lean`): `import_block_spec_pvm` and
  `import_block_spec_interp`. They concern the Rust entry point `import_block`
  (`crates/jam-block/src/import.rs`). It takes a decoded block, computes the state root and H_X
  (Blake2b) and the ring domain itself, and runs block import with the proved crypto (Blake2b,
  Keccak, Ed25519 with SHA-512, the Bandersnatch VRF and Ring VRF). Its result lifts to
  `JAM.importBlockWith P (JAM.cryptoFor srs (JAM.ringDomainOf P)) chain (stateOf s) (blockOf b)`, and
  an accepted post-state satisfies `StateInvR`.
- **Parametric layer** (`Discharge.lean`, `Closed.lean`): `import_block_with_spec` (crypto as a
  parameter) and the closed `import_block_spec_pvm/_interp`. Both have `_inv` variants that also
  export StateInvR.
- **Chain headline and ARM64 corollary** (core child, in #199): `Chain`, `ChainWrapper`, and
  `lean-isa/RecompArm64/BlockImport.lean`. StateCap is derived per block (`stateCap_of_inv`);
  `DisputesCapJ` and `hcap` are gone.
- **Witnesses:** `import_block_spec_witness` and the Witness.lean corollaries are reject-path only.
  They show the hypotheses are jointly satisfiable, not that a block is ever accepted.
- **Audit:** an independent audit of #199 at 711bef2 found nothing critical. Every finding is fixed
  at 6083b14b. CI there is all green, including both axiom jobs (lean and lean-isa).
- **Remaining hypotheses** (each has a README preconditions row):
  - `StateInv P (stateOf s)` and `StateInvR s`;
  - `BlockAccOK` (AccGasBound ∧ BlockRoom ∧ PreimageCap);
  - `AcctCap` (undischarged: nothing in Lean discharges it);
  - `ParamsOK P`;
  - `h64` (2^32 < usize max);
  - the physical-capacity sizes `hfit`, `hxparts`, `hgfit` and `hser`;
  - the sorted-input facts `hsort` and `hs`;
  - `hSrs` (the SRS represents jam-lean's);
  - the recompiler/interpreter instance hypotheses (`Rm`, `hinv`, `hok`).

**Adam's open decisions.** #199 is not merged until items 1–4 are decided.
1. **h64.** Keep `2^32 < Usize.max` as a hypothesis (it holds on every 64-bit target), or rework the
   proofs so they don't need it.
2. **The physical-capacity category.** May these size bounds stand as named, undischarged physical
   preconditions, as the preimage count did under option B?
   - `SerialFits` (`hser`): the serialized state fits in usize;
   - `hfit`: every retained header's encoding fits;
   - `hu`: the unsigned header plus 300 octets fits;
   - `hxparts`: the extrinsic's encoded parts fit; cf. `decode_extrinsic_hfit`;
   - `hgfit`: each guarantee's report encoding fits;
   - `hlen`: for the chain theorems (core child).
3. **BlockAccOK's definition.** Accept AccGasBound ∧ BlockRoom ∧ PreimageCap, as approved in the
   assembly statement, as the per-block accumulation hypothesis.
4. **hE (0 < E).** Keep it as a separate hypothesis, or fold it into `ParamsOK`. The parent
   recommends keeping it separate.
5. **An accepting wrapper witness** (optional): a block that imports successfully under the
   hypotheses. The audit asked only that the witnesses be described as reject-path, so none is
   planned unless Adam asks.
6. **Creating a jam-rs-verified-target repo.** This is outward-facing, so it is Adam's call.
7. **Archiving the small-STF child.**
8. **The jam-lean `blockStartOf` fix.** A small jam-lean PR after step 1, followed by a
   jam-lean-target pin bump.

**Next (block-import child):** R4, a tests-only PR that runs the v0.8.1 trace-vector blocks (and the
real genesis for StateInv) through `import_block`, checking that the hypotheses hold on them and the
result matches. It makes no new claims. After #199 merges, the plan's next items are the final
adversarial audit before any claim, then step 2 (binary).

**Merged since the 15:35 update** (main, newest first): #200, #198, #195, #176, #179, #197, #138,
#196, #194, #189, #182, #193, #192, #191, #190, #145, #185, #123, #186, #187, #183, #184, #173,
#177, #174, #178, #175, #170.

**Where things are:** the block-import handoff is `docs/handoff-block-import.md` on branch
`claude/handoff-block-import`. The chain invariant is in `docs/chain-invariant-handoff.md`. The
README "what's proved" and preconditions rows for block import are on #199.

## Update 2026-12-01, later (block-import child)

- #199, #207 and #204 have merged. **#199's squash commit on main (`f3340ea1`) has the subject
  "… (DO NOT MERGE: awaiting Adam)"**: the title still carried the hold text when it was merged,
  after Adam's decisions. The commit is the approved assembly; the subject is wrong and is left as
  is (history is not rewritten).
- The block-import claims audit (`docs/audits/2026-12-01-block-import-claims.md`, #209) is fixed by
  the PR adding `lean/Refines/JamBlock/TraceSorted.lean` (M5) and the README/claims-draft wording
  (M1–M4, M6–M9, NITs).
- Repositories (Adam, 2026-12-01): a conformance-fuzzer target for the Rust node, when it starts, lives
  in this repository (e.g. `crates/jam-rs-target`), not in a separate repo; jam-lean-target is being
  merged into jam-lean. The empty jam-rs-verified-target repo is left for Adam to archive.

## Open items (wind-down, 2026-12-01)

Adam wound the sessions down on 2026-12-01. These are for the next session to pick up.

- **Announcement** (Adam, 2026-12-01): at the Aeneas level (see Goal). The README framing for it
  comes after a fresh independent audit; until then the README's claims are not reframed.
- **Mutation triage.** `mutants.yml` was dispatched on main on 2026-12-01. The 2026-11-30 run had
  failing jobs for jam-recomp-arm64, jam-authorization, jam-reports and jam-statistics. For each
  surviving mutant: strengthen a test, the statement or the bridge, or explain why it is equivalent,
  and record the result in a doc. Not started.
- **Trust and hypotheses analysis** (#210, `docs/audits/2026-12-01-trust-and-hypotheses.md`), with
  these decisions:
  - **Bug, fix first:** `NativeRuntime::call` uses `as_ptr()` where it should use `as_mut_ptr()`
    (`crates/jam-recomp-native/src/lib.rs`, lines 222–226).
  - (1) Replace `AcctCap`/`FootprintInv` with the capacity bound it is used for (a weakening). **Done**
    (`claude/trust-hypotheses-fixes`): `AcctCap` is `AllRounds … EntriesFit`; `StateInv` lost S6b/S6c.
  - (2) Fix the description of `BlockAccOK`'s `BlockRoom` clause. Done in #211: it is service-id room
    (`IdRoom`), not a balance bound; `hAC` is described as undischarged, not trusted (crypto).
  - (3) Starting state: **decided (Adam, 2026-12-01)**: announce "for any starting state satisfying
    the invariant"; `hI` (`StateInv`) and `hs` (`StateInvR`) stay stated assumptions. No proved state
    checker before the announcement (a possible later follow-up).
  - (4) Give `NativeRuntime'` the premise `compile blob = ok m`. **Done** (same branch).
  - (5) Loosen `AccGasBound` from 2^32 to what is needed (about 2^36). **Done**: 2^36 (the need is
    g + g·⌊g/575⌋ < 2^64, about 2^36.58, and ⌊g/575⌋ < 2^32).
  - (6) Add a Rust compile-time 64-bit guard. **Done**: `compile_error!` in `jam-collections`, `jam-hash`,
    `jam-block`.
  - (7) Export `ReportSorted` (done for the trace by `Refines.JamBlock.TraceSorted`) and the final
    `StateInvR`. **Done**: in the postconditions of W, C, D, the ARM64 forms and every chain theorem.
  - (8) Announcement wording per §6 of the analysis.
- **Deferred:** C2 (the decoder round-trip theorem). C1 (one negative test per rejection path of
  `decode_block`) is its own PR; `seq_len_at`'s length check cannot be isolated through
  `decode_block` (an early exit) and is tested at the function level.

## Open items noted

- `Layout.CodeHas` hard-codes 4-byte alignment (#84). Both ARM64 and RISC-V have 4-byte
  instructions. x86 will need a per-ISA alignment field instead.
- New Rust follows the cheap rules in `docs/binary-friendly.md` (adopted, #85). The costly
  rules are decided at the binary-proof spike.

## Standing decisions (Adam)

- **ARM64 first, against LNSym.**
  - LNSym is extended in the fork ascrivener/LNSym, on its `main` branch.
  - Its additions are cross-checked against sail-arm and against hardware (the ARM64 runner).
- **Kernel-only tactics:** no `bv_decide`, `native_decide` or `bv_check`.
- **Recompiler decisions:**
  - D1: memory is related up to `Equiv32`.
  - D2: ı is a u64 at the boundary.
  - D3: the native call is a trusted hypothesis. The trampoline sets X20–X24, with X24 holding
    the exit address (A1).
  - D5: the trusted-base additions in the README.
- **The interpreter is kept,** fully proved.
- **Parallel sessions:** at most 7 children.
- **Compaction** (Adam, 2026-11-30): the cloud environment sets `CLAUDE_CODE_AUTO_COMPACT_WINDOW=400000`, so new sessions auto-compact around 400k tokens without a handoff step. Every session keeps its handoff note current as it works, not only before compacting.
- **Announcements:** none until the import-block proof, crypto included, is done (Adam).

## Where things are

Branches and PRs in flight are listed in each child's handoff note:

- core: §10 of `docs/recompiler-core.md`;
- ALU: `docs/recomp-alu-handoff.md`;
- page memory: a comment on #72;
- LNSym: `PVMDiff/HANDOFF.md` on the fork's `diff-sail` branch;
- outer accumulation (Ψ_A, Δ*, Δ+) and the deposit route: `docs/outer-accumulation-handoff.md`.
