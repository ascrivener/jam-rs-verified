import Spec.JamAccumulate.FinalState
import Refines.JamAccumulate.SeqOK

/-! # The accumulation STF's post-state accounts have fewer than `usize::MAX` storage entries

The `AcctCap` chain (`entriesFit_allRounds`) gives `EntriesFit` at every round's starting state of the
block's Δ+ run. The run's final state is one of those (`Spec.Acc.allRounds_final`), and `accumulate`
changes only `lastAcc`, so the post-state's accounts satisfy the same bound
(`Spec.Acc.accumulate_entries_lt`), which is below `usize::MAX` on a 64-bit `usize`. No hypothesis
beyond the ones `entriesFit_allRounds` already takes, plus `h64`. -/

open Aeneas.Std

namespace Refines.JamAccumulate.Seq

open JAM Spec.Acc

/-- **`accumulate_entries_lt_usize`**: every account of jam-lean's accumulation post-state has fewer
    than `usize::MAX` storage entries, from `DepositOK` of the pre-state (`StateInv`'s deposits),
    `FootprintInv` at every round's starting state (the trusted `AcctCap` row), `AccFits`
    (conservation) and a 64-bit `usize` (`h64`). -/
theorem accumulate_entries_lt_usize (P : Params) (A : AccState) (slot : Nat) (reports : List WorkReport)
    (hd : DepositOK A.pstate.accounts)
    (hfp : AllRounds P A.entropy slot (fun e => FootprintInv e.accounts) (accPrep P A slot reports).2.2
      (accPrep P A slot reports).2.1 [] (accPrep P A slot reports).1 A.pstate A.pstate.alwaysAcc)
    (hfits : AccFits P A slot reports) (h64 : 2 ^ 32 < Usize.max) :
    ∀ res, JAM.accumulate P A slot reports = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a → a.entries.size < Usize.max := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by
    rcases Usize.bounds_eq with h | h <;> rw [h] at h64 ⊢ <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits] at h64 ⊢
  unfold AccFits at hfits
  have hE := entriesFit_allRounds P A.entropy slot _ _ _ _ _ _ hd hfp hfits
  have hB := allRounds_mono P A.entropy slot
    (Q := fun e => ∀ k a, e.accounts.get? k = some a → a.entries.size < Usize.max)
    (fun e he k a h => by have := he k a h; rw [hmax]; omega) _ _ _ _ _ _ hE
  exact accumulate_entries_lt P A slot reports _ hB

end Refines.JamAccumulate.Seq
