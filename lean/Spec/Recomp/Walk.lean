import PVM.Theorems.GasFuel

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

end Spec.Recomp
