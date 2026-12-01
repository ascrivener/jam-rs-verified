import Spec.JamAccumulate.FinalState
import Refines.JamAccumulate.SeqOK

/-! # The accumulation STF's post-state accounts have fewer than `usize::MAX` storage entries

Block import's `AcctCap` row is `EntriesFit` at every round's starting state of the block's Δ+ run
(`entriesFit_allRounds` derives it from `DepositOK` and `FootprintInv`). The run's final state is one of those (`Spec.Acc.allRounds_final`), and `accumulate`
changes only `lastAcc`, so the post-state's accounts satisfy the same bound
(`Spec.Acc.accumulate_entries_lt`), which is below `usize::MAX` on a 64-bit `usize`. No hypothesis beyond
that and `h64` (`accumulate_entries_lt_usize_of_fit`). -/

open Aeneas.Std

namespace Refines.JamAccumulate.Seq

open JAM Spec.Acc

/-- **`accumulate_entries_lt_usize_of_fit`**: every account of jam-lean's accumulation post-state has
    fewer than `usize::MAX` storage entries, from `EntriesFit` at every round's starting state (block
    import's `AcctCap` row) and a 64-bit `usize` (`h64`). -/
theorem accumulate_entries_lt_usize_of_fit (P : Params) (A : AccState) (slot : Nat) (reports : List WorkReport)
    (hE : AllRounds P A.entropy slot EntriesFit (accPrep P A slot reports).2.2
      (accPrep P A slot reports).2.1 [] (accPrep P A slot reports).1 A.pstate A.pstate.alwaysAcc)
    (h64 : 2 ^ 32 < Usize.max) :
    ∀ res, JAM.accumulate P A slot reports = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a → a.entries.size < Usize.max := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by
    rcases Usize.bounds_eq with h | h <;> rw [h] at h64 ⊢ <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits] at h64 ⊢
  have hB := allRounds_mono P A.entropy slot
    (Q := fun e => ∀ k a, e.accounts.get? k = some a → a.entries.size < Usize.max)
    (fun e he k a h => by have := he k a h; rw [hmax]; omega) _ _ _ _ _ _ hE
  exact accumulate_entries_lt P A slot reports _ hB

/-- **`accumulate_entries_lt_usize`**: the same, from `DepositOK` of the pre-state, `FootprintInv` at
    every round's starting state, `AccFits` (conservation) and `h64`, through `entriesFit_allRounds`. -/
theorem accumulate_entries_lt_usize (P : Params) (A : AccState) (slot : Nat) (reports : List WorkReport)
    (hd : DepositOK A.pstate.accounts)
    (hfp : AllRounds P A.entropy slot (fun e => FootprintInv e.accounts) (accPrep P A slot reports).2.2
      (accPrep P A slot reports).2.1 [] (accPrep P A slot reports).1 A.pstate A.pstate.alwaysAcc)
    (hfits : AccFits P A slot reports) (h64 : 2 ^ 32 < Usize.max) :
    ∀ res, JAM.accumulate P A slot reports = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a → a.entries.size < Usize.max := by
  unfold AccFits at hfits
  exact accumulate_entries_lt_usize_of_fit P A slot reports
    (entriesFit_allRounds P A.entropy slot _ _ _ _ _ _ hd hfp hfits) h64

end Refines.JamAccumulate.Seq
