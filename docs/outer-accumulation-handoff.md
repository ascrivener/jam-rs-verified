# Outer accumulation (Ψ_A, Δ₁, Δ*, Δ+) and the deposit route: handoff

Child session `session_01FAPLsbvYSkCQEAkDxa8Kzj` (2026-11-30). Parent: the project parent session.

## PRs and branches

| PR | Branch | Base | State (2026-11-30 06:05 UTC) | Contents |
|---|---|---|---|---|
| #156 | `claude/acc-psi-a` | `claude/accumulate-handler` (#153) | CI green on a985f84; merges right after #153 on the parent's ping | Rust `psi_a.rs`, `outer.rs`, `delta.rs`, `seq.rs`; `psi_a_spec`, `acc_one_spec`, `acc_par_spec`, `acc_seq_spec`, `Models.*_model` witnesses; difftest tag `acc_seq`; rejection-path unit tests (`outer_tests.rs`); README rows; findings R1 |
| #157 | `claude/deposit-route` | `claude/acc-psi-a` (#156) | CI running; merges right after #156 | `Spec/JamAccumulate/Deposit.lean` (DepositOK kept by all of accumulate, `acctCap_of`, `allRounds_*`), `Seq.entriesFit_allRounds`; README rows; findings R2 |

Before merging either: read notifications, merge the base into the head if it moved (#153 was rebased
once; merging its head into #156 conflicted only in README, resolved by keeping #153's hbal/HInv_example
wording plus this branch's rows), rebuild (`lake build Refines`, `lake env lean AxiomCheck.lean`), and
retarget #157 to `main` after #156 merges.

## Theorems (all axiom-clean)

- `Refines.JamAccumulate.PsiA.psi_a_spec`, `acc_one_spec`: Ψ_A and Δ₁ against `JAM.psiA`, `JAM.accOne`.
- `Refines.JamAccumulate.AccPar.acc_par_spec`: Δ* against `JAM.accPar`. Hypotheses: `StateInv e`,
  `MapInv f`, `hsup` (the round's supply < 2^64), `RoundOK` (`Refines/JamAccumulate/SeqOK.lean`).
- `Refines.JamAccumulate.SeqR.acc_seq_spec` (file `Seq.lean`): Δ+ against `JAM.accSeq`, gas `i128`,
  fuel `u128`; also `j ≤ |r|`. Hypotheses: `SeqFits`, `SeqOK`.
- `Spec.Acc.accumulate_dep` and friends: `DepositOK` (threshold, gratis < 2^64) kept by every host call,
  Ψ_M, Ψ_A, Δ*, Δ+ (every round: `allRounds_dep`) and jam-lean's `accumulate`.
- `Refines.JamAccumulate.Seq.entriesFit_allRounds`: `EntriesFit` at every round from `DepositOK` of the
  first state, `AllRounds FootprintInv` (trusted) and `SeqFits`.

## Hypotheses and their discharge (kinds in `SeqOK.lean`'s docstrings; README rows)

- `SeqFits` / `hsup` / Ψ_A's `hfit`: `AccFits` at accPrep's arguments, to be discharged by the
  conservation theorem (accumulation child; blocked on Adam's F8 decision).
- `EntriesFit`: discharged by `entriesFit_allRounds` (#157), leaving `AllRounds FootprintInv` as a
  trusted crypto row (no storage/request key collision; findings R2; approved provisionally as (A′),
  option (B) "tag jam-lean entries by kind" flagged to Adam).
- `DepositOK` of genesis or the loaded state: joins the block-import child's `StateInv`.
- `GasFit` and the post-round gas sum: block limits, undischarged.
- Everything else in `RoundOK`/`SeqOK`/`OneOKJ`: physical capacity, undischarged.

## Interfaces handed over

- The block-import child (accumulate STF top level) has acc_seq's interface, the final SeqOK
  definitions, the u128 fuel change, the approved accumulate_spec shape, and the AcctCap discharge chain
  (`entriesFit_allRounds` plus `allRounds_and` / `allRounds_mono` / `allRounds_of_seqFits`).

## Open items

- Merge #156, then #157, in the parent's slots.
- If Adam picks option (B) for R2, only `FootprintInv`'s proof changes: prove `AllRounds FootprintInv`
  from tagged entries and drop the trusted row.
- The difftest generator does not reach Δ*'s new-service conflict (needs Ω_N code); a unit test and the
  proof cover it.
- Possible next work (parent): binary-level proofs for the outer accumulation code, or assembly help.
