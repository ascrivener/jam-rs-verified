import Spec.JamAccumulate.Fits
import Spec.JamAccumulate.PsiA

/-! # Ψ_A's credited state fits, from the round's supply

`BalanceBound` at each Ψ_A entry of a round follows from the round's supply bound (`SeqFits`'s per-round
conjunct): crediting `s`'s incoming transfers raises the total by at most the transfers' amounts
(`credited_total_le`), and a round's accumulated transfers $\mathbf{t}^!$ are a part of its pending
ones (`roundSplit_tBang_amount_le`). -/

namespace Spec.Acc

open JAM

theorem xfersIn_accInputs (t : List DeferredTransfer) (r : List WorkReport) (s : Nat) :
    xfersIn (accInputs t r s) = t.filter (·.dest == s) := by
  simp [xfersIn, accInputs, List.filterMap_append, List.filterMap_flatMap, List.filterMap_map,
    Function.comp_def]

theorem sum_filter_split (xs : List DeferredTransfer) :
    ((xs.filter (!·.destSupervisor)).map (·.amount)).sum + ((xs.filter (·.destSupervisor)).map (·.amount)).sum =
      (xs.map (·.amount)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : x.destSupervisor <;> simp [h, List.filter_cons] <;> omega

theorem sum_filter_le (p : DeferredTransfer → Bool) (xs : List DeferredTransfer) :
    ((xs.filter p).map (·.amount)).sum ≤ (xs.map (·.amount)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p x <;> simp [h, List.filter_cons] <;> omega

/-- Crediting `s`'s incoming transfers raises the total by at most the transfers' amounts. -/
theorem credited_total_le (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (s : Nat)
    (a : ServiceAccount) (ha : e.accounts.get? s = some a) :
    total (creditedState e s a (accInputs t r s)).accounts ≤ total e.accounts + (t.map (·.amount)).sum := by
  unfold creditedState
  dsimp only
  generalize hX : (((xfersIn (accInputs t r s)).filter (!·.destSupervisor)).map (·.amount)).sum = X
  generalize hY : (((xfersIn (accInputs t r s)).filter (·.destSupervisor)).map (·.amount)).sum = Y
  have hi := total_insert e.accounts s { a with balance := a.balance + X, supervisorBalance := a.supervisorBalance + Y }
  rw [ha] at hi
  dsimp only at hi
  have hw : weight { a with balance := a.balance + X, supervisorBalance := a.supervisorBalance + Y } =
      weight a + X + Y := by simp only [weight]; omega
  have hs := sum_filter_split (xfersIn (accInputs t r s))
  rw [hX, hY, xfersIn_accInputs] at hs
  have hf := sum_filter_le (·.dest == s) t
  omega

/-- **Ψ_A's credited state satisfies `BalanceBound`** when the round's supply is below 2^64. -/
theorem balanceBound_credited (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (s : Nat)
    (a : ServiceAccount) (ha : e.accounts.get? s = some a) (hsup : supply e.accounts t < 2 ^ 64) :
    BalanceBound (creditedState e s a (accInputs t r s)).accounts := by
  have := credited_total_le e t r s a ha
  unfold BalanceBound; unfold supply at hsup; omega

theorem partitionXfers_sum (s : List Nat) (d : Accounts) :
    ∀ (t : List DeferredTransfer) (i : List Nat),
      ((partitionXfers s d t i).1.map (·.amount)).sum + ((partitionXfers s d t i).2.map (·.amount)).sum =
        (t.map (·.amount)).sum
  | [], _ => by simp [partitionXfers]
  | x :: xs, i => by
    have ih := partitionXfers_sum s d xs
    rw [partitionXfers]
    dsimp only
    split
    · simp only [List.map_cons, List.sum_cons]; rw [Nat.add_left_comm, ih]
    · simp only [List.map_cons, List.sum_cons]; rw [Nat.add_assoc, ih]

theorem partitionXfers_fst_amount_le (s : List Nat) (d : Accounts) (t : List DeferredTransfer) (i : List Nat) :
    ((partitionXfers s d t i).1.map (·.amount)).sum ≤ (t.map (·.amount)).sum := by
  have := partitionXfers_sum s d t i; omega

/-- A round's accumulated transfers $\mathbf{t}^!$ carry at most the pending amounts. -/
theorem roundSplit_tBang_amount_le (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) :
    ((roundSplit g t r e f).2.1.map (·.amount)).sum ≤ (t.map (·.amount)).sum := by
  unfold roundSplit
  exact partitionXfers_fst_amount_le _ _ _ _

/-- The round's supply over $\mathbf{t}^!$ is at most its supply over $\mathbf{t}$. -/
theorem supply_tBang_le (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) :
    supply e.accounts (roundSplit g t r e f).2.1 ≤ supply e.accounts t := by
  unfold supply; have := roundSplit_tBang_amount_le g t r e f; omega

end Spec.Acc
