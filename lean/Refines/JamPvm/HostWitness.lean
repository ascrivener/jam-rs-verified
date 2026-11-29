import Refines.JamPvm.PsiH
import Refines.JamPvm.PsiM
import Refines.JamPvm.Mem

/-! # A handler that changes gas, registers, memory and context

`NullHost` and `PanicHost` show that `HostRefines` and `GasNonIncreasing` can be met, but neither
changes anything. `psi_h::CountingHost` (extracted from Rust) changes everything a handler may: it
charges 10 gas (saturating at 0), sets φ₇ := h, writes octet 1 at address 0, and counts its calls in
its context. It refines `countingHostFn` with no hypotheses (the memory write, `write_spec`, needs
none). Adapted from the Ψ_H/Ψ_M delta
audit's witness (finding m2). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-- jam-lean handler matching `CountingHost`: ϱ′ = ϱ − 10 (truncated at 0), φ′ = φ with φ₇ = h,
    μ′ = μ with octet 1 at address 0, and the call counter incremented modulo 2^64. -/
def countingHostFn : PVM.HostFn psi_h.CountingHost := fun h g ω μ x =>
  ⟨.cont, UInt64.ofNat (g.toNat - 10), ω.set 7 (UInt64.ofNat h), μ.write 0 (UInt8.ofNat 1),
    { calls := core.num.U64.wrapping_add x.calls 1#u64 }⟩

theorem countingHostFn_gasNonIncreasing : countingHostFn.GasNonIncreasing := by
  intro h g ω μ x
  simp only [countingHostFn]
  have := g.toNat_lt
  rw [UInt64.toNat_ofNat']
  omega

/-- The Rust `CountingHost` refines `countingHostFn` over **any** memory meeting the `Mem` contract:
    the handler is proved once, for the page memory and the recompiler's native region alike. -/
theorem counting_host_refines_with {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) :
    HostRefinesWith (psi_h.CountingHost.Insts.Jam_pvmPsi_hHost inst) R countingHostFn := by
  intro x h g regs m μ hR
  simp only [psi_h.CountingHost.Insts.Jam_pvmPsi_hHost.call]
  have hu : (if g ≥ 10#u64 then g - 10#u64 else ok 0#u64 : Result U64) ⦃ u => u.val = g.val - 10 ⦄ := by
    split
    · step*
    · simp only [WP.spec_ok]; scalar_tac
  step with hu as ⟨g', hg'⟩
  step with regs_set_spec as ⟨r, hr⟩
  step with hok.2.2.2.1 m μ 0#u32 1#u8 hR as ⟨m', hm'⟩
  simp only [lift, Std.bind_ok]
  simp only [WP.spec_ok, hostStatusOf, countingHostFn]
  refine ⟨trivial, ?_, trivial, ?_, ?_⟩
  · rw [UInt64.toNat_ofNat', uint64_ofNat_toNat, hg']
    have h2 : g.val < 2 ^ 64 := by scalar_tac
    omega
  · rw [hr]; rfl
  · exact hm'

/-- The Rust `CountingHost` refines `countingHostFn` on the page memory. -/
theorem counting_host_refines :
    HostRefines (psi_h.CountingHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) countingHostFn :=
  (hostRefines_iff_with _ _).mpr (counting_host_refines_with _ _ memory_memOK)

/-- `psi_h_spec` applied to `CountingHost`: only `h64` and `MemInv` of the starting memory remain. -/
theorem psi_h_counting (p : Slice U8) (i : Usize) (gas : U64) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : psi_h.CountingHost) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h (psi_h.CountingHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) p i gas regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHOf countingHostFn p i gas regs mem x).status ∧
      r.1.2.1.val = (psiHOf countingHostFn p i gas regs mem x).pc ∧
      r.1.2.2.1.val = (psiHOf countingHostFn p i gas regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHOf countingHostFn p i gas regs mem x).charged ∧
      regsOf r.2.1 = (psiHOf countingHostFn p i gas regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHOf countingHostFn p i gas regs mem x).mem ∧
      r.2.2.2 = (psiHOf countingHostFn p i gas regs mem x).ctx ∧
      MemInv r.2.2.1 ⦄ :=
  psi_h_spec _ _ countingHostFn_gasNonIncreasing counting_host_refines p i gas regs mem x h64
    hinv

/-- `psi_m_spec` applied to `CountingHost`: only `h64` remains. -/
theorem psi_m_counting (b a : Slice U8) (i : Usize) (gas : U64) (x : psi_h.CountingHost)
    (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m (psi_h.CountingHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf countingHostFn b i gas a x).1 ∧
      invOutputOf r.1.2 = (psiMOf countingHostFn b i gas a x).2.1 ∧
      r.2 = (psiMOf countingHostFn b i gas a x).2.2 ⦄ :=
  psi_m_spec _ _ countingHostFn_gasNonIncreasing counting_host_refines b a i gas x h64

end Refines.JamPvm
