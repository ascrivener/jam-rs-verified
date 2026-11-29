import Refines.JamPvm.Exec
import Refines.JamPvm.Init

/-! # Ψ from Y's output

`psi_spec` needs `MemInv` on the starting memory. This corollary takes the memory from
`standard_init` (whose theorem establishes `MemInv`), so its only hypothesis is `h64`. -/

open Aeneas Aeneas.Std Result jam_pvm Bridge.Pvm

namespace Refines.JamPvm

/-- If `standard_init b a` returns `some t`, then jam-lean's `Y` returns the bridged `t`, and `psi` run
    from `t` (code, registers, RAM) returns jam-lean's Ψ from that state. Only hypothesis: `h64`. -/
theorem psi_standard_init (b a : Slice U8) (h64 : 2 ^ 32 < Usize.max)
    (t : alloc.vec.Vec U8 × Std.Array U64 13#usize × memory.Memory)
    (ht : blob.standard_init b a = ok (some t))
    (i : Usize) (gas : U64) (charged : Bool) :
    PVM.standardInit (byteArray b) (byteArray a) =
        some (byteArray (alloc.vec.Vec.deref t.1), regsOf t.2.1, memoryOf t.2.2) ∧
    exec.psi (alloc.vec.Vec.deref t.1) i gas charged t.2.1 t.2.2 ⦃ r =>
      MemInv r.2.2 ∧
      statusOf r.1.1 = (PVM.psi (byteArray (alloc.vec.Vec.deref t.1)) i.val (UInt64.ofNat gas.val)
        charged (regsOf t.2.1) (memoryOf t.2.2)).status ∧
      r.1.2.1.val = (PVM.psi (byteArray (alloc.vec.Vec.deref t.1)) i.val (UInt64.ofNat gas.val)
        charged (regsOf t.2.1) (memoryOf t.2.2)).pc ∧
      r.1.2.2.1.val = (PVM.psi (byteArray (alloc.vec.Vec.deref t.1)) i.val (UInt64.ofNat gas.val)
        charged (regsOf t.2.1) (memoryOf t.2.2)).gas.toNat ∧
      r.1.2.2.2 = (PVM.psi (byteArray (alloc.vec.Vec.deref t.1)) i.val (UInt64.ofNat gas.val)
        charged (regsOf t.2.1) (memoryOf t.2.2)).charged ∧
      regsOf r.2.1 = (PVM.psi (byteArray (alloc.vec.Vec.deref t.1)) i.val (UInt64.ofNat gas.val)
        charged (regsOf t.2.1) (memoryOf t.2.2)).regs ∧
      memoryOf r.2.2 = (PVM.psi (byteArray (alloc.vec.Vec.deref t.1)) i.val (UInt64.ofNat gas.val)
        charged (regsOf t.2.1) (memoryOf t.2.2)).mem ⦄ := by
  have hY := Refines.JamPvmInit.standard_init_spec b a h64
  rw [ht, WP.spec_ok] at hY
  obtain ⟨hEq, hInv⟩ := hY
  refine ⟨hEq.symm, ?_⟩
  exact psi_spec _ i gas charged t.2.1 t.2.2 h64 (hInv t rfl)

end Refines.JamPvm
