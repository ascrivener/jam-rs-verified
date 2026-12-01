import PVM.Exec
import Spec.JamPvm.Terminator

/-! # Characterisations of jam-lean's control flow (GP v0.8.1 §A.3–A.4)

`next`, instruction and basic-block starts $\varpi$, the block of an index $\mathfrak{L}$, and the jumps
`sjump`, `branch`, `djump`, each restated in paper terms. The refinement proofs use only these. -/

namespace Spec.Pvm

open PVM

/-- $\imath + 1 + \text{skip}(\imath)$. -/
theorem next_eq (P : Program) (i : Nat) : P.next i = i + 1 + P.skip i := rfl

/-- $\mathbf{k}_n$, 0 outside $\mathbf{k}$. -/
theorem maskAt_eq (P : Program) (n : Nat) :
    P.maskAt n = if h : n < P.mask.size then P.mask[n] else false := by
  unfold Program.maskAt; split <;> simp_all

/-- `n` starts a valid instruction: $n < |\mathbf{c}| \wedge \mathbf{k}_n = 1 \wedge \zeta_n \in U$. -/
theorem isInstrStart_eq (P : Program) (n : Nat) :
    P.isInstrStart n = (decide (n < P.code.size) && P.maskAt n && (formatOf? (P.zeta n)).isSome) := rfl

/-- `n` follows a terminator iff some $m = n - 1 - d$, $d < 25$, is a terminator's index with
    $m + 1 + \text{skip}(m) = n$. -/
theorem followsTerminator_iff (P : Program) (n : Nat) :
    P.followsTerminator n = true ↔ ∃ d < 25, d + 1 ≤ n ∧ n - 1 - d < P.code.size ∧
      P.maskAt (n - 1 - d) = true ∧ isTerminator (P.zeta (n - 1 - d)) = true ∧
      P.next (n - 1 - d) = n := by
  simp [Program.followsTerminator, List.any_eq_true, and_assoc]

/-- $n \in \varpi$: $(n = 0 \vee n$ follows a terminator$) \wedge n$ starts an instruction. -/
theorem isBlockStart_eq (P : Program) (n : Nat) :
    P.isBlockStart n = ((n == 0 || P.followsTerminator n) && P.isInstrStart n) := rfl

/-- An integer target: never a block start if negative. -/
theorem isBlockStartInt_eq (P : Program) (b : Int) :
    P.isBlockStartInt b = if b < 0 then false else P.isBlockStart b.toNat := rfl

/-- Indices at or past $|\mathbf{c}|$ start no instruction, hence no block. -/
theorem isBlockStart_of_ge (P : Program) (n : Nat) (h : P.code.size ≤ n) : P.isBlockStart n = false := by
  simp [Program.isBlockStart, Program.isInstrStart, show ¬ n < P.code.size by omega]

/-- $\mathfrak{L}(\imath)$: the greatest block start in $[1, \imath]$, else 0. -/
theorem blockStartOf_zero (P : Program) : P.blockStartOf 0 = 0 := rfl

theorem blockStartOf_succ (P : Program) (n : Nat) :
    P.blockStartOf (n + 1) = if P.isBlockStart (n + 1) then n + 1 else P.blockStartOf n := rfl

/-- No block start lies at or above $|\mathbf{c}|$, so $\mathfrak{L}(\imath)$ is unchanged when the search
    starts at $\min(\imath, |\mathbf{c}|)$. -/
theorem blockStartOf_min_size (P : Program) (i : Nat) :
    P.blockStartOf (min i P.code.size) = P.blockStartOf i := by
  induction i with
  | zero => simp
  | succ n ih =>
    by_cases h : n + 1 ≤ P.code.size
    · rw [Nat.min_eq_left h]
    · rw [blockStartOf_succ, isBlockStart_of_ge P (n + 1) (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      rw [← ih]
      congr 1
      omega

/-- sjump (GP §A.4). -/
theorem sjump_eq (P : Program) (i : Nat) (b : Int) :
    P.sjump i b = if P.isBlockStartInt b then (.cont, b.toNat) else (.panic, i) := rfl

/-- branch (GP §A.4). -/
theorem branch_eq (P : Program) (i : Nat) (b : Int) (c : Bool) :
    P.branch i b c = if !P.isBlockStartInt b || !P.isBlockStart (P.next i) then (.panic, i)
      else if !c then (.cont, P.next i) else (.cont, b.toNat) := rfl

/-- djump (GP eq. `jumptablealignment`, $\mathsf{Z}_A = 2$). -/
theorem djump_eq (P : Program) (i a : Nat) :
    P.djump i a = if a = 2 ^ 32 - 2 ^ 16 then (.halt, i)
      else if a = 0 ∨ a > P.jumpTable.size * 2 ∨ a % 2 ≠ 0 then (.panic, i)
      else if P.isBlockStart (P.jumpTable.getD (a / 2 - 1) 0) then (.cont, P.jumpTable.getD (a / 2 - 1) 0)
      else (.panic, i) := rfl

end Spec.Pvm
