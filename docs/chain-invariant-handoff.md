# Chain invariant: handoff note

**Wording rule (parent, 2026-11-30):** until S4 `ready` and S5 `stats` are fields of `StateInv`, no
doc or PR calls it "the chain invariant" without saying which are pending. S4 `ready` is a field on
main (#178); S5 `stats` is a field on `claude/chain-inv-5` (stacked on #173). Once that merges the
rule no longer applies.

Owner: the chain-invariant child (formerly the outer-accumulation child). Branch `claude/chain-inv`.
The parent approved the statement on 2026-11-30.

**Status (2026-11-30, late):** `claude/chain-inv-6` (stacked on `claude/chain-inv-5`) adds L1–L8
(`Spec/StateInv/AccLengths.lean`, `Spec/StateInv/Lengths.lean`, field `lengths`), preserved through
block import with no hypotheses (`lengths_preserved`). `StateInv` now needs C ≥ 2 (`two_le_of_stateInv`);
`stateInv_minimal` takes `2 ≤ C`. Still to do: S1–S4 block wrappers, then `stateInv_preserved`.

**Earlier status (2026-11-30, 21:10):** #171 merged (643f08c): R-c through block import and S6a
at block level. `claude/chain-inv-3` (PR open) adds `Spec/StateInv/Def.lean`: the `StateInv`
structure (S1, S2, S3, S4 `ready` via #159's `ReadyBound` on `accView σ`, S4a, S4b, S6a–c, R-c; S5
pending until #173), `checkStateInv` + `checkStateInv_iff`, the witnesses `stateInv_witness_tiny/full`
on `minimalState`; `Spec/StateInv/DisputesStage.lean` (S1 and S2 through the disputes stage); and
`Tools/StateInvTraces.lean` (not in the build). Trace results with S4 included: real v0.8.1 (#117 head
af66762) 2008/2008 states pass; upgraded v0.8.0 2008/2008. `Bridge.Block.StateInvR` agreed with the
block-import child: one structure in their `Bridge/JamBlock/State.lean`, fields accounts/alwaysAcc (R1),
disputes (R2), rho = full RhoInv (R3), recent (R4), ready/accumulated (R5), plus their serviceStats.
Next: S5 field and S1–S3 block wrappers on #173; S4 at block level; `disputes_rhoInv`;
`stateInv_preserved`.

**Earlier status (17:30):** #164 merged (b28f21a). Branch `claude/chain-inv-2` (for the
stateInv_preserved PR): R-c is proved through block import (`Spec/StateInv/Block.lean`: `alwaysAccSize_preserved`, via
`importBlockWith_acc`, which also gives σ′'s ω and ξ from the accumulation run). S6a is proved too (`balanceBound_preserved`, given BlockRoom).
Still to do: S4 (after #159), the disputes wrapper (after #117), S1/S2/S3 block-level wrappers, the
`StateInv` structure, and `stateInv_preserved`.

## What it delivers
1. `StateInv params σ` on jam-lean's `State` (semantic bounds) and `stateInv_preserved`:
   `StateInv params σ → importBlockWith … σ B = .ok (σ′, t) → StateInv params σ′`.
2. `StateInvR s` on the Rust State (representation invariants). The block-import child's
   `import_block_with_spec` concludes `StateInvR s′`, using lemmas from here.
3. `check_state_inv` (Rust), proved to decide `StateInvR s ∧ StateInv params (stateOf s)`, run on
   genesis and on every v0.8.1 trace state. `stateInv_genesis`.

The block-import child owns the Rust `State` type, `Bridge.Block.stateOf`, the stages, and
`import_block_with_spec`.

## Conjuncts and status

| Conjunct | Meaning | File / lemma | Status |
|---|---|---|---|
| S1 `RhoBound` | \|ρ\| = C; each pending report has ≤ I digests and ≤ J deps | `Spec/StateInv/Rho.lean`: `clearNonPositive_rhoBound`, `assurances_rhoBound` (also \|R\| ≤ C, R's reports `ReportOK`), `guarantees_rhoBound` | done; disputes wrapper needs #117's `disputesTransition_eq` |
| S2 ψ growth | \|ψ_G\|, \|ψ_B\|, \|ψ_W\| ≤ 16τ; \|ψ_O\| ≤ 32τ | `Spec/StateInv/Disputes.lean`: `posterior_growth`, `psiBound_step`, `psiBound_cap` (StateCap), `psiBound_empty`, `verdicts_length` | done on `disputesPosterior`; the step from `disputesTransition` (ok gives ψ′ = posterior with ≤ 16/16/16) needs #117's `disputesTransition_eq` |
| S3 `BeltBound` | \|β_B\| ≤ τ + 1 | `Spec/StateInv/History.lean`: `mmr_append_length`, `beltBound_step` | done |
| S4 `ReadyBound` (#159), S4a deps ≤ J, S4b \|ξ\| = E and ξ entries ≤ C(E+1) | queues | `StateInv.ready/readyDeps/accumulated` (Def.lean), `readyBound_accView_iff` | fields + checker done; block-level preservation via `accumulate_readyBound` to do |
| S5 `StatsBound` | block-import-stages | `statsBound_preserved` | exists (block-import-stages) |
| S6a `BalanceBound` | total < 2^64 | `Spec/StateInv/Block.lean`: `balanceBound_preserved` (via #162's `accumulate_total_le` and `integrateProvisions_total`); hypothesis `∀ pre, throughGuarantees … = .ok pre → BlockRoom params (accPreOf σ pre) H_T pre.avail` | done (block level) |
| S6b `DepositOK`, S6c `FootprintInv` | deposits, entries ≤ items | `Spec/StateInv/Accounts.lean`: `preimages_dep`, `preimages_footprint`; accumulation: `accumulate_dep` (#157), (A′) row | preimages done |
| R-c `alwaysAccSize` (new, parent-approved via the block-import child, 2026-11-30) | \|χ_Z\| ≤ ⌊2^32/12⌋ = 357913941 (accumulate_spec's SeqOK needs f = χ_Z to fit usize; zero-gas entries mean gas gives no bound) | `Spec/StateInv/Privileged.lean`: `bless_aa`, `dispatch_aa`, `psiA_aa`, `accPar_aa`, `accumulate_aa` (bless reads 12n bytes, so 12n ≤ 2^32 and ≤ n keys; accPar's merge takes the manager's χ_Z or keeps the prior one); field `StateInv.alwaysAccSize`; also in check_state_inv | done: `alwaysAccSize_preserved` (block level) |
| S6d `PreimageReq` | preimages have requests | — | **dropped** (Adam, 2026-11-30, option B): preimages' `Cap post 256` is an undischarged physical-capacity precondition; (A′) is unchanged |
| R1–R5 | sortedness, RhoInv | stage specs; new `disputes_rhoInv` (audit M1) | not started; disputes is on #117 |

Not in StateInv: AccGasBound and BlockRoom (both per block), the undischarged (A′) row `AcctCap`, and per-run fits
(the block-import child's).

## Limitations to state in the preconditions table
- S2 and S3 are indexed by τ, so `check_state_inv` can reject a GP-valid but unusual loaded state
  (a large ψ at a small τ). The parent accepted this.

## Next steps
1. S2, once ownership is settled.
2. Done on chain-inv-3: `Spec/StateInv/DisputesStage.lean` (S1 to ρ†, S2 through disputes). R3 through disputes: `Refines.JamDisputes.disputes_transition_spec_rho` (claude/chain-inv-4 PR; parent chose option (a), additive, old spec kept as a corollary).
3. S4, S4a, S4b at block level (#159's `accumulate_readyBound`, with `importBlockWith_acc` and
   `readyBound_accView_iff`; needs `ReportsBound` of the available reports from `assurances_rhoBound`).
4. Combine all of these into `stateInv_preserved` (with the block-import-stages stage split).
5. The Rust `check_state_inv` (extending `crates/jam-block/src/inv.rs` once block-import-stages
   merges), plus runs on genesis and the traces.
