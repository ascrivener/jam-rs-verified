import Spec.Recomp.Step
import Spec.Recomp.Invocation

/-! # Ψ respects GP's equality of RAM (docs/recompiler-core.md §6.2, item 7)

`Agree32 μ ν`: the same access mode on each of the 2^20 pages of $\mathbb{N}_{2^{32}}$ and the same octet
at every index. It is the same proposition as `RecompilerCore.Equiv32`, restated here so that
`Spec` does not import `Recomp`.

* `exec_agree32`: regular execution from agreeing memories gives the same status, index,
  registers, reads and writes, and agreeing memories. jam-lean's `exec` touches μ only through
  `readN` (loads) and `writeN` (stores).
* `memoryException_agree32`: ε^μ asks `readable`/`writable` only at `x mod 2^32`, i.e. about pages
  below 2^20.
* `freeStep_agree32`, `step_agree32`, `psi_agree32`: the same for Ψ₁ without and with gas, and
  for Ψ.
-/

namespace Spec.Recomp

open PVM

/-- GP's equality of RAM on $\mathbb{N}_{2^{32}}$. -/
def Agree32 (μ ν : Memory) : Prop :=
  (∀ k, k < 2 ^ 20 → μ.pages.get? k = ν.pages.get? k) ∧ ∀ i, μ.read i = ν.read i

theorem Agree32.refl (μ : Memory) : Agree32 μ μ := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem write_agree32 {μ ν : Memory} (h : Agree32 μ ν) (a : Nat) (v : UInt8) :
    Agree32 (μ.write a v) (ν.write a v) := by
  refine ⟨fun k hk => h.1 k hk, fun j => ?_⟩
  rw [Memory.read_write, Memory.read_write]
  split
  · rfl
  · exact h.2 j

theorem writeN_agree32 : ∀ (bs : List UInt8) {μ ν : Memory} (a : Nat), Agree32 μ ν →
    Agree32 (μ.writeN a bs) (ν.writeN a bs)
  | [], _, _, _, h => h
  | b :: bs, _, _, a, h => by
    simp only [Memory.writeN_cons]
    exact writeN_agree32 bs (a + 1) (write_agree32 h a b)

theorem readable_agree32 {μ ν : Memory} (h : Agree32 μ ν) (x : Nat) :
    μ.readable (x % two32) = ν.readable (x % two32) := by
  have hk : x % two32 / pageSize < 2 ^ 20 := by
    simp only [two32, pageSize]; omega
  simp only [Memory.readable, h.1 _ hk]

theorem writable_agree32 {μ ν : Memory} (h : Agree32 μ ν) (x : Nat) :
    μ.writable (x % two32) = ν.writable (x % two32) := by
  have hk : x % two32 / pageSize < 2 ^ 20 := by
    simp only [two32, pageSize]; omega
  simp only [Memory.writable, h.1 _ hk]

theorem memoryException_agree32 {μ ν : Memory} (h : Agree32 μ ν) (r w : List Nat) :
    memoryException μ r w = memoryException ν r w := by
  unfold memoryException
  simp only [readable_agree32 h, writable_agree32 h]

/-- Regular execution respects `Agree32`. -/
theorem exec_agree32 {μ ν : Memory} (h : Agree32 μ ν) (P : Program) (i : Nat) (ins : Instr)
    (ω : Regs) :
    (P.exec i ins ω μ).status = (P.exec i ins ω ν).status ∧
    (P.exec i ins ω μ).pc = (P.exec i ins ω ν).pc ∧
    (P.exec i ins ω μ).regs = (P.exec i ins ω ν).regs ∧
    (P.exec i ins ω μ).reads = (P.exec i ins ω ν).reads ∧
    (P.exec i ins ω μ).writes = (P.exec i ins ω ν).writes ∧
    Agree32 (P.exec i ins ω μ).mem (P.exec i ins ω ν).mem := by
  have hr : ∀ a k, μ.readN a k = ν.readN a k := fun a k => readN_congr h.2 a k
  unfold Program.exec
  split <;> (try split) <;> simp only [hr, true_and] <;>
    first | exact h | exact writeN_agree32 _ _ h

/-- The gas-free step respects `Agree32`. -/
theorem freeStep_agree32 {μ ν : Memory} (h : Agree32 μ ν) (P : Program) (i : Nat) (ω : Regs) :
    (P.freeStep i ω μ).1 = (P.freeStep i ω ν).1 ∧ (P.freeStep i ω μ).2.1 = (P.freeStep i ω ν).2.1 ∧
    (P.freeStep i ω μ).2.2.1 = (P.freeStep i ω ν).2.2.1 ∧
    Agree32 (P.freeStep i ω μ).2.2.2 (P.freeStep i ω ν).2.2.2 := by
  obtain ⟨hs, hp, hg, hrd, hw, hm⟩ :=
    exec_agree32 h P i ((P.decode i).getD (.noArgs .trap)) ω
  rw [freeStep_eq, freeStep_eq, memoryException_agree32 h, hrd, hw]
  generalize memoryException ν _ _ = e
  rcases e with _ | _ | a
  · simp only [Spec.Pvm.finalState_none]; exact ⟨hs, hp, hg, hm⟩
  · simp only [Spec.Pvm.finalState_panic, true_and]; exact h
  · simp only [Spec.Pvm.finalState_fault, true_and]; exact h

/-- Ψ₁ respects `Agree32`. -/
theorem step_agree32 {μ ν : Memory} (h : Agree32 μ ν) (P : Program) (i : Nat) (gas : UInt64)
    (ch : Bool) (ω : Regs) :
    (P.step i gas ch ω μ).status = (P.step i gas ch ω ν).status ∧
    (P.step i gas ch ω μ).pc = (P.step i gas ch ω ν).pc ∧
    (P.step i gas ch ω μ).gas = (P.step i gas ch ω ν).gas ∧
    (P.step i gas ch ω μ).charged = (P.step i gas ch ω ν).charged ∧
    (P.step i gas ch ω μ).regs = (P.step i gas ch ω ν).regs ∧
    Agree32 (P.step i gas ch ω μ).mem (P.step i gas ch ω ν).mem := by
  by_cases hg : (P.chargeGas i gas ch).1 = .cont
  · obtain ⟨hs, hp, hr, hm⟩ := freeStep_agree32 h P i ω
    rw [step_of_cont P i gas ch ω μ hg, step_of_cont P i gas ch ω ν hg]
    exact ⟨hs, hp, rfl, by rw [hs], hr, hm⟩
  · rw [step_of_ne_cont P i gas ch ω μ hg, step_of_ne_cont P i gas ch ω ν hg]
    exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩

/-- **Ψ respects GP's equality of RAM**: from agreeing memories, the same exit reason, index,
    gas, charged flag and registers, and agreeing memories. -/
theorem psi_agree32 (p : ByteArray) : ∀ (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs)
    {μ ν : Memory}, Agree32 μ ν →
    (psi p i gas ch ω μ).status = (psi p i gas ch ω ν).status ∧
    (psi p i gas ch ω μ).pc = (psi p i gas ch ω ν).pc ∧
    (psi p i gas ch ω μ).gas = (psi p i gas ch ω ν).gas ∧
    (psi p i gas ch ω μ).charged = (psi p i gas ch ω ν).charged ∧
    (psi p i gas ch ω μ).regs = (psi p i gas ch ω ν).regs ∧
    Agree32 (psi p i gas ch ω μ).mem (psi p i gas ch ω ν).mem := by
  suffices H : ∀ N i gas ch ω, runMeasure p i gas ch < N → ∀ {μ ν : Memory}, Agree32 μ ν →
      (psi p i gas ch ω μ).status = (psi p i gas ch ω ν).status ∧
      (psi p i gas ch ω μ).pc = (psi p i gas ch ω ν).pc ∧
      (psi p i gas ch ω μ).gas = (psi p i gas ch ω ν).gas ∧
      (psi p i gas ch ω μ).charged = (psi p i gas ch ω ν).charged ∧
      (psi p i gas ch ω μ).regs = (psi p i gas ch ω ν).regs ∧
      Agree32 (psi p i gas ch ω μ).mem (psi p i gas ch ω ν).mem from
    fun i gas ch ω _ _ h => H _ i gas ch ω (Nat.lt_succ_self _) h
  intro N
  induction N with
  | zero => intro _ _ _ _ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    intro i gas ch ω hN μ ν h
    rw [Spec.Pvm.psi_eq, Spec.Pvm.psi_eq]
    cases hP : deblob p i with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩
    | some P =>
      dsimp only
      obtain ⟨hs, hp, hg, hc, hr, hm⟩ := step_agree32 h P i gas ch ω
      rw [← hs, ← hp, ← hg, ← hc, ← hr]
      generalize hst : (P.step i gas ch ω μ).status = st
      cases st with
      | cont =>
        have hlt := Spec.Pvm.step_measure_lt P i ω μ p gas ch hP hst
        exact ih _ _ _ _ (by omega) hm
      | halt => exact ⟨rfl, rfl, rfl, rfl, rfl, hm⟩
      | panic => exact ⟨rfl, rfl, rfl, rfl, rfl, hm⟩
      | oog => exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩
      | fault a => exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩
      | host x => exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩

/-! ## Ψ₁ never changes page access modes -/

theorem writeN_pages : ∀ (bs : List UInt8) (μ : Memory) (a : Nat), (μ.writeN a bs).pages = μ.pages
  | [], _, _ => rfl
  | b :: bs, μ, a => by
    simp only [Memory.writeN_cons]
    rw [writeN_pages bs]
    rfl

theorem exec_pages (P : Program) (i : Nat) (ins : Instr) (ω : Regs) (μ : Memory) :
    (P.exec i ins ω μ).mem.pages = μ.pages := by
  unfold Program.exec
  split <;> (try split) <;> simp only [writeN_pages]

theorem freeStep_pages (P : Program) (i : Nat) (ω : Regs) (μ : Memory) :
    (P.freeStep i ω μ).2.2.2.pages = μ.pages := by
  rw [freeStep_eq]
  generalize memoryException μ _ _ = e
  rcases e with _ | _ | a
  · simp only [Spec.Pvm.finalState_none]; exact exec_pages P i _ ω μ
  · simp only [Spec.Pvm.finalState_panic]
  · simp only [Spec.Pvm.finalState_fault]

end Spec.Recomp
