import PVM.Theorems.GasFuel
import PVM.Exec

/-! # The 𝔳_blob walk, for the compiler's layout (docs/recompiler-core.md §2.2)

The compiler (`crates/jam-recomp-arm64/src/compile.rs`) lays templates out contiguously in index
order, placing exactly the indices where `vInst` holds (and `decode` returns `some`). Its proof uses
jam-lean's program only through these lemmas. -/

namespace Spec.Recomp

open PVM

/-- In a program passing 𝔳_blob, the instruction after a valid non-terminator is a valid
    instruction start, and no index strictly between them is one. -/
theorem next_valid_of_nonterm {P : Program} {i : Nat} (hb : P.vBlob = true)
    (hi : P.vInst i = true) (ht : isTerminator (P.zeta i) = false) :
    P.vInst (P.next i) = true ∧ ∀ j, i < j → j < P.next i → P.vInst j = false := by
  have hsz := Program.vBlob_size hb
  have hi' := hi
  simp only [Program.vInst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi'
  refine ⟨(Program.vBlobAux_chain P hsz _ 0 hb i (Nat.zero_le _) (by omega) hi'.1.2).2 ht,
    fun j hij hjn => ?_⟩
  cases hv : P.vInst j with
  | false => rfl
  | true =>
    simp only [Program.vInst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hk : j - (i + 1) < P.skip i := by unfold Program.next at hjn; omega
    have := P.maskExt_of_lt_skip i hk
    rw [show i + 1 + (j - (i + 1)) = j by omega, ← P.maskAt_eq_maskExt hv.1.1.2,
      hv.1.2] at this
    cases this

/-- A valid instruction start decodes. -/
theorem decode_some_of_vInst {P : Program} {i : Nat} (h : P.vInst i = true) :
    ∃ ins, P.decode i = some ins :=
  Option.isSome_iff_exists.1 (Program.decode_isSome (Program.vInst_isValidOpcode h))

theorem isBlockStart_of_int {P : Program} {b : Int} (h : P.isBlockStartInt b = true) :
    P.isBlockStart b.toNat = true := by
  unfold Program.isBlockStartInt at h
  split at h
  · cases h
  · exact h

/-- A static jump that continues lands on a block start. -/
theorem sjump_cont {P : Program} {i : Nat} {b : Int} (h : (P.sjump i b).1 = .cont) :
    P.isBlockStart (P.sjump i b).2 = true := by
  unfold Program.sjump at h ⊢
  by_cases hb : P.isBlockStartInt b = true
  · rw [if_pos hb]; exact isBlockStart_of_int hb
  · rw [if_neg hb] at h; cases h

/-- A branch that continues (taken or not) lands on a block start. -/
theorem branch_cont {P : Program} {i : Nat} {b : Int} {c : Bool} (h : (P.branch i b c).1 = .cont) :
    P.isBlockStart (P.branch i b c).2 = true := by
  unfold Program.branch at h ⊢
  by_cases h1 : P.isBlockStartInt b = true
  · by_cases h2 : P.isBlockStart (P.next i) = true
    · have : (!P.isBlockStartInt b || !P.isBlockStart (P.next i)) = false := by simp [h1, h2]
      rw [if_neg (by simp [this])] at h ⊢
      cases c
      · exact h2
      · exact isBlockStart_of_int h1
    · have : (!P.isBlockStartInt b || !P.isBlockStart (P.next i)) = true := by simp [h2]
      rw [if_pos this] at h; cases h
  · have : (!P.isBlockStartInt b || !P.isBlockStart (P.next i)) = true := by simp [h1]
    rw [if_pos this] at h; cases h

/-- In a program passing 𝔳_blob, a block start is a valid instruction start. -/
theorem vInst_of_isBlockStart {P : Program} {t : Nat} (hb : P.vBlob = true)
    (h : P.isBlockStart t = true) : P.vInst t = true := by
  have hsz := Program.vBlob_size hb
  simp only [Program.isBlockStart, Program.isInstrStart, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Program.vInst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨hsz, by omega⟩, h.2.1.2⟩, h.2.2⟩

/-- A valid instruction start is inside the code. -/
theorem lt_of_vInst {P : Program} {t : Nat} (h : P.vInst t = true) : t < P.code.size := by
  simp only [Program.vInst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

end Spec.Recomp
