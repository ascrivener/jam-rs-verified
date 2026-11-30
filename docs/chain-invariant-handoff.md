# Chain invariant: handoff note

Owner: the chain-invariant child (formerly the outer-accumulation child). Branch `claude/chain-inv`.
The parent approved the statement on 2026-11-30.

**Current status (2026-11-30, 14:20):** all-clear given; #164 merged with main at 8a54481, CI running, merge on green.
Answered the block-import child: `StateInv.balance` (S6a), `StateInvR.rho` (R3; `assurances_rhoInv` gives ReportSorted of R),
and stateInv_preserved's extra hypotheses: (A′) and BlockRoom only. Earlier: PR #164 (S1/S2/S3/S6b-c lemmas) is green locally with main merged in
(db784e9), on HOLD per the parent until main's "lean/Generated is up to date" check is fixed. On the
all-clear: merge main, wait for green, read notifications, squash-merge, check main's next CI run.
`stateInv_preserved` comes in a later PR, after #117, #159, #162 and block-import-stages land.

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
| S4 `ReadyBound` (#159), S4a deps ≤ J, S4b \|ξ\| = E and ξ entries ≤ C(E+1) | queues | — | after #159 merges (reuse `accumulate_readyBound`) |
| S5 `StatsBound` | block-import-stages | `statsBound_preserved` | exists (block-import-stages) |
| S6a `BalanceBound` | total < 2^64 | #162 `accumulate_total_le` + `importBlockWith_balEq` | pending #162 |
| S6b `DepositOK`, S6c `FootprintInv` | deposits, entries ≤ items | `Spec/StateInv/Accounts.lean`: `preimages_dep`, `preimages_footprint`; accumulation: `accumulate_dep` (#157), (A′) row | preimages done |
| R-c `alwaysAccSize` (new, parent-approved via the block-import child, 2026-11-30) | \|χ_Z\| ≤ ⌊2^32/12⌋ = 357913941 (accumulate_spec's SeqOK needs f = χ_Z to fit usize; zero-gas entries mean gas gives no bound) | planned: `Spec/StateInv/Privileged.lean` (bless reads 12n bytes, so 12n ≤ 2^32 and ≤ n keys; accPar's merge takes the manager's χ_Z or keeps the prior one); field `StateInv.alwaysAccSize`; also in check_state_inv | to do, with stateInv_preserved |
| S6d `PreimageReq` | preimages have requests | — | **dropped** (Adam, 2026-11-30, option B): preimages' `Cap post 256` is an undischarged physical-capacity precondition; (A′) is unchanged |
| R1–R5 | sortedness, RhoInv | stage specs; new `disputes_rhoInv` (audit M1) | not started; disputes is on #117 |

Not in StateInv: AccGasBound and BlockRoom (both per block), the (A′) trusted row, and per-run fits
(the block-import child's).

## Limitations to state in the preconditions table
- S2 and S3 are indexed by τ, so `check_state_inv` can reject a GP-valid but unusual loaded state
  (a large ψ at a small τ). The parent accepted this.

## Next steps
1. S2, once ownership is settled.
2. After #117: the disputes wrapper for S1 (ρ† = `clearNonPositive ρ v`) and `disputes_rhoInv`.
3. After #159: S4, S4a, S4b.
4. Combine all of these into `stateInv_preserved` (with the block-import-stages stage split).
5. The Rust `check_state_inv` (extending `crates/jam-block/src/inv.rs` once block-import-stages
   merges), plus runs on genesis and the traces.
