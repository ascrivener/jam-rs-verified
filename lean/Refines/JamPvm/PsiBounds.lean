import Generated.JamPvm.Funs
import Spec.JamPvm.PsiBounds

/-! # The size hypotheses of the PVM theorems, discharged at Ψ

`hc : |c| + 25 ≤ usize::MAX` (control flow, gas charging), `hlen : 256 · (|c| + 2) ≤ usize::MAX`
(the block cost) and `hi : i + 25 ≤ usize::MAX` for `i < |c|` (`next`, `branch`) follow from
deblob's $|\mathbf{c}| \le \mathsf{Z}_C = 2^{25}$ and the shared platform fact `h64 : 2^32 < usize::MAX`
(then `usize` has 64 bits). -/

open Aeneas Aeneas.Std

namespace Refines.JamPvm

open jam_pvm

/-- The arithmetic core: code of at most $2^{25}$ octets, on a 64-bit `usize`, meets `hc`, `hlen`
    and `hi`. -/
theorem psi_bounds_of_size (prog : program.Program) (hZ : prog.code.length ≤ 2 ^ 25)
    (h64 : 2 ^ 32 < Usize.max) :
    prog.code.length + 25 ≤ Usize.max ∧
    256 * (prog.code.length + 2) ≤ Usize.max ∧
    ∀ i : Usize, i.val < prog.code.length → i.val + 25 ≤ Usize.max := by
  have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by scalar_tac
  rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] at hm
  · omega
  · refine ⟨by omega, by omega, fun i hi => by omega⟩

/-- The size hypotheses at Ψ: for a program deblob returns (`hd`) whose code the Rust slice holds
    (`hP`), on a 64-bit `usize` (`h64`), `hc`, `hlen` and `hi` hold. -/
theorem psi_bounds (prog : program.Program) {p : ByteArray} {i₀ : Nat} {P : PVM.Program}
    (hd : PVM.deblob p i₀ = some P) (hP : prog.code.length = P.code.size)
    (h64 : 2 ^ 32 < Usize.max) :
    prog.code.length + 25 ≤ Usize.max ∧
    256 * (prog.code.length + 2) ≤ Usize.max ∧
    ∀ i : Usize, i.val < prog.code.length → i.val + 25 ≤ Usize.max :=
  psi_bounds_of_size prog (hP ▸ Spec.Pvm.PsiBounds.deblob_code_le hd) h64

end Refines.JamPvm
