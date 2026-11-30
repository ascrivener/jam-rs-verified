# Handoff: block-import child (session_01FAPLsb97hZz9MEiMibsjTF), 2026-11-30 14:40 UTC

Child of the parent session_01FAPLsdKXq86WuSpB5fCYVg. Owns the accumulation STF top level (#159), block
import (stages, `import_block_with_spec`, closed `import_block_spec`), the Rust `State` type and
`Bridge.Block.stateOf`.

## CURRENT STATUS (2026-11-30 21:30 UTC), read this first

**Merged**
- #159 (ea47fad).
- #172 acc-cap (f0219d6): `psiAGasOK_holds`, hP dropped, provisions via `ss_prov_le`.

**#174 `claude/reports-anchor`** (worktree /home/user/wt-anchor). LookupAnchor becomes an instance trait (`known(&self, x)`; `guarantees`/`second_pass` take `anchor: &A` after params). Mechanical re-proof: each theorem gains `a : A`, and hA becomes `AnchorRefines (ainst.known a) g`. Independent of the stack. Merge on green (lane rule: no need to chase main).

**Waiting**
- **#173 `claude/block-import-stages` @ 79a4b0d** (CI green). Waits for #129, which is held by the parent.
  When #129 lands: merge main into the branch (worktree /home/user/wt-stages), run extract.sh, `lake build Refines`, AxiomCheck, push, wait for CI green, read notifications, squash-merge, check main's CI, tell the parent.

**§1, branch `claude/block-import-state` @ f30c437** (pushed; no PR yet; worktree /home/user/wt-s1)
- Stack: main f0219d6 + #129 (5b83c0d) + #123 (5342991) + #173.
- Parent approved the statement on 4 conditions; all four are met:
  - one StateInvR: agreed with the core child, who maps it to their R1–R5;
  - a 27-field table in the `Bridge/JamBlockState.lean` module doc;
  - a width table in docs/jam-block.md;
  - each ParamsOK conjunct names its theorem.
- Content:
  - `crates/jam-block/src/state.rs` (flat `State`);
  - `Bridge.Block.stateOf`, `StateInvR` (accounts, alwaysAcc, serviceStats, disputes, rho : RhoInv, recent, ready, accumulated; keep this field order, as the core child asked), `stateOf_injective`;
  - `Refines/JamBlock/Params.lean`: `ParamsOK` (digests, items_pos, tickets) and paramsOK_full/tiny/fuzz.
- G_T < 2^32 was dropped from ParamsOK (the parent approved).
- New jam-block deps: jam-account, jam-accumulate, jam-collections, jam-disputes, jam-history, jam-safrole.
- Build and AxiomCheck pass (7330 theorems).
- Open the PR once #129, #123 and #173 merge: rebase/merge main, run extract, update the README rows. The PR body needs the Claims section, the 27-field table and the width list.

**§3, branch `claude/block-import-baleq`** (pushed; stack main + #173 + #171). `Spec.BlockBalanceAt.importBlockWith_balEq_at`. Open the PR after #173 and #171 merge.

**`claude/block-import-fn`** (on top of block-import-state + reports-anchor; worktree /home/user/wt-s1; head 02737260)
- `crates/jam-block/src/import.rs`: `import_block_with` in jam-lean's order. `root` and `xh` are arguments for now (a thin wrapper later calls `state_root` from the small-STF child, branch claude/state-root, and `extrinsic_hash` from the hash child). `BlockError::Internal` must be proved unreachable, and blockErrorOf must never map it to a jam-lean error (parent's condition; list the lemma in Claims).
- The local `Extrinsic`/`Block` copy must stay textually identical to the hash child's. Switch to `jam_codec::{Extrinsic, Block}` when their types-only PR lands.
- `crates/jam-block/src/anchor.rs`: `ancestry` builds the anchor from ancestors plus the own header, and import passes it, so the `A` type parameter is gone. `Refines.JamBlock.Anchor.ancestry_known` gives AnchorRefines for `lookupAnchorKnown (ancestors ++ [H])`.
- `lean/Refines/JamBlock/ImportHelpers.lean`: `eds_spec`, `copy_hashes_spec`, `hashes_eq_spec`.
- Still to spec: tickets_mark_eq, epoch_mark_eq, clone_recents, known_packages (needs capacity bounds; flag any that StateInv doesn't give). Then the import_block_with_spec skeleton over throughGuarantees_stages. Send the statement to the parent first.
- AxiomCheck: 7363 theorems.

**Next**
- §3 PR after #171 and #173.
- R3 corollary.
- R4 after check_state_inv.
- §2 and §2b.
- n5, M2, OneOKJ.
- R5 Claims.

## Branches and PRs

- **#135 (jam-block step 1a): MERGED** to main as 0ebfdce (squash). Main CI on it was fully green.
- **#159, `claude/acc-stf` @ 6996959** (base `claude/acc-psi-a`): the accumulation STF.
  - CI is green on 6996959.
  - **Merge order (parent):** after #156 → #157 → #160. Retarget the base as the stack merges.
  - **On #160 landing in its base:**
    - add `psiAGasOK_holds` (`fun e s g i => ⟨Spec.Acc.psiA_gasUsed_le .., Spec.Acc.psiA_xferW_le ..⟩`; `xferW` is definitionally `Spec.AccGas.xferCost`);
    - **drop `hP` from `accumulate_spec_gas` directly** (parent's decision: no separate variant);
    - mark the README `hP` row discharged.
- **`claude/block-import-stages` @ 2784e2e** (main merged in after #135's squash; local build OK, AxiomCheck 5590, extraction reproduces lean/Generated).
  - Content:
    - `throughGuarantees_stages`;
    - `Spec.BlockStats` (StatsBound, `statsBound_preserved`);
    - `Spec.BlockBalance.importBlockWith_balEq` (audit m3 docstring done, 8a65b42);
    - `crates/jam-block/src/inv.rs` with `Refines.JamBlock.Inv.stats_bound_ok_spec`.
  - Its PR waits for #117, #129, #132 (#121, #136 merged).
- **Merge hold lifted** (parent, 14:07; main green on 674a1de). One merge at a time; read notifications just before; check main after; if red, HOLD and tell parent.
- **New rule:** a PR editing any crate's .rs re-runs scripts/extract.sh against current main (merge main first) just before merging, and commits the Generated diff.
- #156 and #157 are merged. #159 is being retargeted to main: main merged into claude/acc-stf, conflicts resolved (re-applied my 10-file diff onto main's versions), extraction rerun, build in progress.
- **Merge rule** (Adam turned off "require up to date"): merge when green, read notifications first, check main's next CI after each merge, and stop and report if it is red.

## #159 content (accumulate STF)

- **Main theorems:**
  - `Refines.JamAccumulate.Stf.accumulate_spec`, `accumulate_spec'`, `accumulate_model`, `outcomeOf_injective`;
  - corollaries `accumulate_spec_digests` (hN, hTG) and `accumulate_spec_gas` (hN, hP, hg).
- **N bound:**
  - `Spec.AccTop.stats_N_le`;
  - `ReadyBound`, `ReportsBound`, `accumulate_readyBound`, `accFinish_ready_bound/_all`;
  - `Stf.accDigestsFit_of` (params condition I·C·(E+1) < 2^32).
- **T and G bounds:** `Spec/AccGas.lean`: `roundGasOK_of`, `accSeq_gas`, `stats_TG_le` (575·T ≤ g; **G ≤ g + g·⌊g/575⌋**, *not* G ≤ g, because gas circulates through transfers).
- **`Stf.AccGasBound`** (accPrep's g < 2^32): **approved by Adam as a per-block state assumption** (not in StateInv; bless can change χ_Z). Needs G_T < 2^32 too.
- **docs/findings.md F9:** π_S statistics are unbounded in GP v0.8.1 (corrected wording). F8 is the accumulation child's; new findings start at F10.

## Split with the core child (session_01FAPLsbvYSkCQEAkDxa8Kzj), approved by the parent

- **Core child owns:**
  - `StateInv params σ` (jam-lean) and `StateInvR` (Rust);
  - `stateInv_preserved` over `importBlockWith`;
  - `check_state_inv_spec`, `stateInv_genesis`, and per-stage projection lemmas, including `prepCap_of_stateInv`.
  - They took the ρ digest conjunct, |σ.avail| = C and the RhoInv chain (audit M1). Their draft is S1–S6 (S2/S3 τ-indexed, an accepted limitation).
  - Files: they write only new files (`lean/Spec/StateInv.lean`, `lean/Refines/JamBlock/StateInv*.lean`, `crates/jam-block/src/state_inv.rs`) until my stages PR merges. inv.rs, Inv.lean and BlockStats stay in my PR.
- **I own:**
  - the Rust `State` type and `Bridge.Block.stateOf` (+ injectivity; they believe no length conjuncts are needed under R1–R5, so tell them if one is);
  - `import_block_with_spec`, taking StateInv as its only state hypothesis and concluding `StateInvR s′`;
  - the closed `import_block_spec`.

## Assembly statement: drafted in docs/assembly-statement-draft.md, sent to the parent + core child for review (open Q1–Q3)

It must include:
1. `import_block_with_spec` (parametric in crypto `c`), its only state hypothesis StateInv, plus per-block AccGasBound and BlockRoom (at the actual η′₀ and available reports) and `ParamsOK params`. `ParamsOK` collects I·C·(E+1) < 2^32, G_T < 2^32 and maxBlockTickets fitting u32, with witnesses for Params.full/tiny.
2. **Closed `import_block_spec : … = JAM.importBlock …`** with every crypto parameter instantiated with proved instances, and the recompiler as the headline instance:
   - Zip215 Ed25519 + the proved SHA-512;
   - the crypto child's BsVrf/BsRing instances (hash-free versions, after trait unification);
   - jam-hash Blake2b/Keccak.
   Its only remaining crypto trust items: **the shipped SRS** (README preconditions row, crypto audit n3) and the schemes' cryptographic soundness (not proved).
3. **Refined `importBlockWith_balEq`** naming η′₀ and the newly available reports (parent's decision), so #162's `accumulate_total_le` needs BlockRoom only for the actual values.
4. **Audit n5:** the Rust assembly reproduces `throughGuarantees_stages`' exact inputs:
   - assurances reads ρ†, the prior κ and |κ′|;
   - guarantees reads σ.accounts and `known` from the pre-disputes σ.avail;
   - Safrole's entropy is c.bsOut H_V, taken before the seal check.
5. **Audit M2:** π′_S/π′_C fit.
   - Accumulation field: via stats_TG_le + accDigestsFit_of under AccGasBound.
   - Refinement, imports, xt and exports: via the safrole/serialize child's `Spec.Reports.LoadOK` / `guarantees_ok_load` (branch claude/stf-audit-fixes).
   - π′_C: via `Refines.JamStatistics.coreStats_fits_bridged` (needs av.length ≤ coreCount, from S1 + `assurances_ok_length`).
   - Add a preconditions row labelled GP gap A78. README:147's π′_S wording is mine.
6. Extend StatsBound/README to the per-block π′_C/π′_S obligations.

## Other notes

- Repo rules: statement first; every hypothesis in the README preconditions table with a witness; Claims section in PRs; never force-push.
- `gh api` REST only (no GitHub MCP, no GraphQL porcelain).
- Main CI takes about 50 min; `scripts/extract.sh` regenerates all crates (about 10 min); `lake env lean AxiomCheck.lean` runs the axiom check.

## Core child's answers (14:13)
- Q1: the capacity items (AccFits/SeqFits/SeqOK/GasFit/AccRunCap) are mine, as per-block conditions. They prove the projections PrepCap (from S1/S4/S4a/S4b), AccFits (from S6a + BlockRoom) and EntriesFit (from S6a–c). The rest needs the parent's decision: a 64-bit argument or a per-block hypothesis.
- Q2: S6a = BalanceBound σ.accounts. Its preservation lands after #162.
- Q3: use assurances_rhoInv (claude/stf-audit-fixes, Refines/JamAssurances/Inv.lean:160) directly.
- TODO in the stages PR: delete the duplicate Bridge/JamBlock.lean ReportSorted (identical to Bridge/JamCodec.lean:312) and use Bridge.ReportSorted.

## Parent's review of the assembly statement (14:13): shape APPROVED; proof work on §1, §3–§6 may start
- R1: the closed theorem is at `JAM.importBlock` with `JAM.cryptoFor srs (ringDomainOf params)` (Adam's option C: 512 for tiny/fuzz, 2048 for full). The domain comes from params; say so in the docstring; tie hsrs to that domain.
- R2: add paramsOK_fuzz.
- R3: a chaining corollary with the core child's stateInv_preserved. List any extra hypotheses; add none silently. Core child says stateInv_preserved needs (A′) AllRounds FootprintInv (the trusted row) and BlockRoom; AccGasBound probably not.
- R4: a difftest/vector check running check_state_inv plus the BlockAccOK quantities (g < 2^32, BlockRoom) on the v0.8.1 trace vectors' blocks that reach accumulation. Report how many pass.
- R5: the Claims section lists what is not proved: the schemes' soundness, the shipped SRS, FootprintInv/AcctCap, per-block BlockAccOK, and the τ-indexed checker.
- Q1: do (c) wherever block limits or StateInv bound the count; send the parent the EXACT residue (each conjunct and why it is unbounded). Do NOT add PhysCap. Adam's option B covers the preimage count only.
- Names: `StateInv.balance` (S6a), `StateInvR.rho : StateInvR s → Bridge.RhoInv s.avail`, then assurances_rhoInv.

## Q1 classification, sent to the parent at 14:35 (proofs of the (c) items pending)
- (c), mine: counts of digests/reports/transfers, GasFit and the post-round sums, run outputs, depLen (J=8), OneOKJ (W_R / LoadOK).
- From StateInv: totalLen ξ, readyLen ω, EntriesFit.
- Residue:
  - R-a: RoundOK(6) preimages.size. Probably Adam's option B; asked the parent to confirm.
  - R-b: |provisions| ≤ gas. Needs `psiA_provisions_le`; proposed for the accumulation child.
  - R-c: |χ_Z| < 2^32/12. Proposed as a StateInv conjunct (core child).
- Asked the parent who owns the jam-lean pin bump for `JAM.cryptoFor`/`ringDomainOf` (absent at the pin), which the closed §2 needs.

## 14:50 update
- **PR #169** (claude/jam-lean-de9fc64 @ 34e178c): jam-lean pin 224d892 → de9fc64. Locally the full build is green and AxiomCheck has 5725. Subscribed. Merge on green, then tell the parent (they warn the others to re-sync).
- #159 (claude/acc-stf @ ad23379): main merged in, local build green, retargeted to main. Waits for #160.
- Q1 decisions (parent):
  - R-a = Adam's option B, as a per-block `PreimageCap` conjunct of BlockAccOK, on the run.
  - R-b: the accumulation child owns `psiA_provisions_le`.
  - R-c: core child, `StateInv.alwaysAccSize : σ.alwaysAcc.size ≤ 357913941`, in their Spec/StateInv/Privileged.lean and in check_state_inv.
  - README: mark RoundOK (1), (2), (4), (5) "discharged by <lemma>" as each lands.
- Parent: import_block_with_spec also takes `hsR : StateInvR s` (representation invariant). The preconditions table says how StateInvR is established (genesis constructor/decoder, or undischarged). Drop the "ONLY state hypothesis" wording. The R3 chaining corollary carries the (A′) FootprintInv row explicitly.
- R1: use `JAM.cryptoFor srs (JamCrypto.Ring.domainSize V)` with V from params; `crypto_eq_cryptoFor` covers full.
- Next: the (c) capacity lemmas on a branch off claude/acc-stf, after #169 merges (avoids a pin rebuild).

## 15:30 update
- **claude/acc-cap @ db678e9** (based on acc-stf + #169's pin): Spec/AccCap.lean, Refines/JamAccumulate/SeqCap.lean (seqOK_of, AllRes/RoundRes, usize_max_eq), StfCap.lean (accSeqOK_of, accRunCap_of, accumulate_spec_cap). Build green, AxiomCheck 5901. README rows updated. Open its PR after #159 and #169 merge (merge main in first).
- hpar now includes C·(E+1) < 2^32 → add it to ParamsOK (told the parent).
- Still open from Q1: OneOKJ (RoundOK 2) via W_R/LoadOK at block import; PrepCap via the core child.
- Core child: `StateInv.alwaysAccSize : σ.alwaysAcc.size ≤ 357913941`.

## 15:20 update
- **#169 MERGED** (squash 35c7834; jam-lean pin de9fc64). Parent told. Main CI on 35c7834 needs checking.
- **#160 MERGED** (3a62ceb). On #159: psiAGasOK_holds added, hP dropped (b3dce5a8). Main (with #169) merged in locally, build running. Then push, CI green, merge #159 (after main CI on 35c7834 is green).
- acc-cap (ecbe5e24): hpar is now I·C·(E+1) < 2^32 ∧ 0 < I (C·(E+1) derived; parent OK'd). After #159 merges, merge main, drop its own hP use (psiAGasOK_holds), open the PR.
- psiA_provisions_le is on main (no hypotheses). Use it to discharge RoundRes (5) in acc-cap.
- 2026-11-30: #169 MERGED (35c7834). #159 now has main merged in (4d9da449, pushed). Extract shows no Generated diff, build is green, AxiomCheck 6079. Waiting for #159 CI and main CI on 35c7834, then squash-merge.
- 2026-11-30 later:
  - #164 merged into main.
  - #159 has main re-merged (8c1870fa, pushed); waiting for CI.
  - Parent's NEW MERGE RULE: lanes merge in parallel, each once its own CI is green on a head that contains current main.
  - acc-cap @ 3beae319 (pushed): acc-stf merged in, hP dropped, RoundRes (5) discharged (accOf_prov, ss_prov_le). AxiomCheck 6148. PR body drafted in scratchpad/cap-pr.md; open the PR after #159 merges (merge main first).
  - Parent asked for import_block_spec_interp (Ψ_M through the interpreter, invokeRefinesInv_interp). It is near-free; it is §2b of the draft.
  - Core child, claude/chain-inv-2 (Spec/StateInv/Block.lean): importBlockWith_acc, alwaysAccSize_preserved, balanceBound_preserved. BlockAccOK now takes their form, `∀ pre, throughGuarantees … = .ok pre → … (accPreOf σ pre) B.header.slot pre.avail`.
  - Core child, claude/chain-inv-3 (Spec/StateInv/Def.lean): structure StateInv with fields rho, psi, belt, readyDeps, accumulated, balance, deposit, footprint, alwaysAccSize; ready and stats are added later. The checker is checkStateInv, with checkStateInv_iff.
- 2026-11-30 18:40:
  - **#159 MERGED** (ea47fad).
  - **#172 opened** (claude/acc-cap, worktree /home/user/wt-cap).
  - **#173 opened**: stages, claude/block-import-stages, worktree /home/user/wt-stages, includes the ReportSorted dedupe and README/docs rows.
  - Both are subscribed; merge each on green CI once its head contains current main (re-merge if main moves; parallel lanes).
  - Parent held #129 until #159; that hold is now released.
  - Next work: block import §1 (State type and stateOf, ParamsOK, import_block_with_spec), R3, R4, §2/§2b, §3, n5, M2, OneOKJ.
  - Worktrees share the main checkout's .lake/packages via symlink; build copied; tools/bin symlinked.
