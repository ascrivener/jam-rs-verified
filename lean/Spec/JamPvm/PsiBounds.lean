import PVM.Theorems.BlobLimits

/-! # deblob's bound on the code (GP v0.8.1 eq. `deblob`), as `Refines/JamPvm/PsiBounds.lean` uses it

Cites jam-lean's `Blob.parse?_limits`; the refinement proofs use only this lemma. -/

namespace Spec.Pvm.PsiBounds

open PVM

/-- Every program deblob returns has at most $\mathsf{Z}_C = 2^{25}$ octets of code. -/
theorem deblob_code_le {p : ByteArray} {i : Nat} {P : Program} (h : deblob p i = some P) :
    P.code.size ≤ 2 ^ 25 := by
  unfold deblob at h
  cases hp : Blob.parse? p with
  | none => simp [hp] at h
  | some Q =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; exact (Blob.parse?_limits hp).1
    · cases h

end Spec.Pvm.PsiBounds
