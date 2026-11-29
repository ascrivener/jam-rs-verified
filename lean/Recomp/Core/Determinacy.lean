import Recomp.Core.Relation
import Spec.JamPvm.Memory
import Spec.JamPvm.ExecMem

/-!
# Determinacy of the relations (docs/recompiler-core.md §2.3)

The bridge-injectivity analogue for the PVM ↔ machine relations: a machine state represents at
most one PVM state (`relDeterminate`) and at most one Ψ result (`exitDeterminate`), up to the
paper's equality of RAM on $\mathbb{N}_{2^{32}}$ (`Equiv32`). Both hold for every target and layout,
with no hypotheses.
-/

namespace RecompilerCore

open PVM

theorem permByte_injective : Function.Injective permByte := by
  intro a b h
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
    first | rfl | exact absurd h (by decide)

theorem statusWords_injective : Function.Injective statusWords := by
  intro a b h
  cases a <;> cases b <;> simp_all [statusWords] <;> exact UInt64.toBitVec_inj.mp h

theorem Equiv32.refl (μ : Memory) : Equiv32 μ μ := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem Equiv32.symm {μ ν : Memory} (h : Equiv32 μ ν) : Equiv32 ν μ :=
  ⟨fun k hk => (h.1 k hk).symm, fun i => (h.2 i).symm⟩

theorem Equiv32.trans {μ ν ρ : Memory} (h₁ : Equiv32 μ ν) (h₂ : Equiv32 ν ρ) : Equiv32 μ ρ :=
  ⟨fun k hk => (h₁.1 k hk).trans (h₂.1 k hk), fun i => (h₁.2 i).trans (h₂.2 i)⟩

/-- jam-lean's equality of RAM implies `Equiv32`. -/
theorem Equiv32.of_equiv {μ ν : Memory} (h : μ.Equiv ν) : Equiv32 μ ν :=
  ⟨fun k _ => by rw [h.1], h.2⟩

variable {T : Target} {L : Layout}

/-- `MemRel` determines μ up to `Equiv32`. -/
theorem memRel_equiv32 {s : T.isa.State} {μ ν : Memory} (h₁ : MemRel T L s μ)
    (h₂ : MemRel T L s ν) : Equiv32 μ ν := by
  refine ⟨fun k hk => permByte_injective ((h₁.2 k hk).symm.trans (h₂.2 k hk)), fun i => ?_⟩
  have hlt : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h := UInt8.toBitVec_inj.mp ((h₁.1 _ hlt).symm.trans (h₂.1 _ hlt))
  rwa [Spec.Pvm.read_mod, Spec.Pvm.read_mod] at h

/-- `RegsRel` determines φ. -/
theorem regsRel_eq {s : T.isa.State} {φ φ' : Regs} (h₁ : RegsRel T s φ) (h₂ : RegsRel T s φ') :
    φ = φ' := by
  apply Vector.ext
  intro k hk
  have h := UInt64.toBitVec_inj.mp ((h₁ ⟨k, hk⟩).symm.trans (h₂ ⟨k, hk⟩))
  simpa only [Spec.Pvm.regs_get_eq, Fin.getElem_fin] using h

/-- **A machine state represents at most one PVM state**, up to `Equiv32` on memory. (ı, ϱ̃) are
    determined through the entry address; `LayoutSpec` makes the entries of valid indices
    distinct. -/
theorem relDeterminate : RelDeterminate T L := by
  intro s i i' gas gas' ch ch' φ φ' μ μ' h₁ h₂
  exact ⟨h₁.2.1.symm.trans h₂.2.1,
    UInt64.toBitVec_inj.mp (h₁.2.2.1.symm.trans h₂.2.2.1),
    regsRel_eq h₁.2.2.2.1 h₂.2.2.2.1, memRel_equiv32 h₁.2.2.2.2 h₂.2.2.2.2⟩

/-- **A machine state represents at most one Ψ result**, up to `Equiv32` on memory and ı mod 2^64
    (Ψ's ı is at most |𝐜| ≤ 2^25 or the entry index, which is a `u64` at the call boundary). -/
theorem exitDeterminate : ExitDeterminate T L := by
  intro s r r' h₁ h₂
  obtain ⟨-, -, hk, hp, hpc, hg, hch, hr, hm⟩ := h₁
  obtain ⟨-, -, hk', hp', hpc', hg', hch', hr', hm'⟩ := h₂
  refine ⟨statusWords_injective (Prod.ext (hk.symm.trans hk') (hp.symm.trans hp')), ?_,
    UInt64.toBitVec_inj.mp (hg.symm.trans hg'), ?_, ?_, memRel_equiv32 hm hm'⟩
  · have h := congrArg BitVec.toNat (hpc.symm.trans hpc')
    simpa only [BitVec.toNat_ofNat] using h
  · have h := hch.symm.trans hch'
    cases hc : r.charged <;> cases hc' : r'.charged <;> simp_all
  · apply Vector.ext
    intro k hk
    have h := UInt64.toBitVec_inj.mp ((hr ⟨k, hk⟩).symm.trans (hr' ⟨k, hk⟩))
    simpa only [Spec.Pvm.regs_get_eq, Fin.getElem_fin] using h

end RecompilerCore
