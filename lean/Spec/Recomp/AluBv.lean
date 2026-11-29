import Spec.JamPvm.Alu
import Spec.JamPvm.Exec
import PVM.Logic.Free

/-! # The ALU rows as `BitVec 64` operations (docs/recompiler-core.md §6.2 item 3)

jam-lean states `threeRegAlu`, `twoRegImmAlu` and `twoRegAlu` over ℕ and ℤ. A machine
template computes on 64-bit words. Each `row_<op>_bv` here restates one row, for register values
`x y z : UInt64`, as a `BitVec 64` expression of `x.toBitVec`, `y.toBitVec`, `z.toBitVec`. The
statement is about the register value jam-lean stores, `UInt64.ofNat (row …)`.

Target-neutral: nothing here mentions an ISA. Proofs go through the `Spec.Pvm.row_*` facts of
`Spec/JamPvm/Alu.lean`, never jam-lean's definitions. -/

namespace Spec.Pvm

open PVM PVM.Num PVM.Exec

/-! ## Registers -/

/-- Reading a register after writing one. -/
theorem regs_get_set (ω : Regs) (d k : RegIdx) (v : UInt64) :
    Regs.get (ω.set d v) k = if k = d then v else ω.get k := by
  simp only [Regs.get]
  by_cases h : k = d
  · subst h; simp
  · simp only [h, ite_false]
    simp only [Fin.getElem_fin]
    rw [Vector.getElem_set_ne]; exact fun e => h (Fin.ext e).symm

/-! ## The gas-free step on a non-memory ALU row

`Program.freeStep` (Ψ₁ without the gas stage) on a three-register, two-register or
two-register-immediate ALU row: ▸ to ı + 1 + skip(ı), one register written, memory unchanged.
These are the non-memory corollaries of the general `freeStep` characterisation. -/

theorem freeStep_threeReg (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (op : ThreeRegOp)
    (a b d : RegIdx) (h : P.decode i = some (.threeReg op a b d)) :
    P.freeStep i ω μ = (.cont, P.next i,
      ω.set d (UInt64.ofNat (threeRegAlu op (ω.get a).toNat (ω.get b).toNat (ω.get d).toNat)), μ) := by
  simp only [Program.freeStep, h, Option.getD_some, exec_threeReg, memoryException_nil, Program.finalState]
  simp

theorem freeStep_twoReg (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (op : TwoRegOp)
    (d a : RegIdx) (h : P.decode i = some (.twoReg op d a)) :
    P.freeStep i ω μ = (.cont, P.next i,
      ω.set d (UInt64.ofNat (twoRegAlu op (ω.get a).toNat)), μ) := by
  simp only [Program.freeStep, h, Option.getD_some, exec_twoReg, memoryException_nil, Program.finalState]
  simp

theorem freeStep_twoRegImm (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (op : TwoRegImmOp)
    (a b : RegIdx) (x : UInt64) (v : Nat)
    (hv : twoRegImmAlu op (ω.get a).toNat (ω.get b).toNat x.toNat = some v)
    (h : P.decode i = some (.twoRegImm op a b x)) :
    P.freeStep i ω μ = (.cont, P.next i, ω.set a (UInt64.ofNat v), μ) := by
  simp only [Program.freeStep, h, Option.getD_some, exec_twoRegImm P i ω μ op a b x v hv,
    memoryException_nil, Program.finalState]
  simp

/-! ## ALU rows do not end a block -/

theorem zeta_lt (P : Program) (i : Nat) : P.zeta i < 256 := by
  unfold Program.zeta
  cases h : P.code[i]? with
  | none => simp
  | some v => simpa using v.toBitVec.isLt

/-- The decoded form fixes the argument format of ζ_ı. -/
theorem formatOf_of_decode_threeReg (P : Program) (i : Nat) (op : ThreeRegOp) (a b d : RegIdx)
    (h : P.decode i = some (.threeReg op a b d)) : formatOf? (P.zeta i) = some .threeReg := by
  cases hf : formatOf? (P.zeta i) with
  | none => simp [Program.decode, hf] at h
  | some f => cases f <;> simp [Program.decode, hf] at h ⊢

theorem formatOf_of_decode_twoReg (P : Program) (i : Nat) (op : TwoRegOp) (d a : RegIdx)
    (h : P.decode i = some (.twoReg op d a)) : formatOf? (P.zeta i) = some .twoReg := by
  cases hf : formatOf? (P.zeta i) with
  | none => simp [Program.decode, hf] at h
  | some f => cases f <;> simp [Program.decode, hf] at h ⊢

theorem formatOf_of_decode_twoRegImm (P : Program) (i : Nat) (op : TwoRegImmOp) (a b : RegIdx)
    (x : UInt64) (h : P.decode i = some (.twoRegImm op a b x)) :
    formatOf? (P.zeta i) = some .twoRegImm := by
  cases hf : formatOf? (P.zeta i) with
  | none => simp [Program.decode, hf] at h
  | some f => cases f <;> simp [Program.decode, hf] at h ⊢

theorem isTerminator_of_format (n : Nat) (hn : n < 256) (f : ArgFormat)
    (hf : f = .threeReg ∨ f = .twoReg ∨ f = .twoRegImm) (h : formatOf? n = some f) :
    isTerminator n = false := by
  have key : ∀ n, n < 256 → (formatOf? n = some .threeReg ∨ formatOf? n = some .twoReg ∨
      formatOf? n = some .twoRegImm) → isTerminator n = false := by decide +kernel
  apply key n hn
  rcases hf with rfl | rfl | rfl <;> simp [h]

theorem isTerminator_of_decode_threeReg (P : Program) (i : Nat) (op : ThreeRegOp) (a b d : RegIdx)
    (h : P.decode i = some (.threeReg op a b d)) : isTerminator (P.zeta i) = false :=
  isTerminator_of_format _ (zeta_lt P i) _ (.inl rfl) (formatOf_of_decode_threeReg P i op a b d h)

theorem isTerminator_of_decode_twoReg (P : Program) (i : Nat) (op : TwoRegOp) (d a : RegIdx)
    (h : P.decode i = some (.twoReg op d a)) : isTerminator (P.zeta i) = false :=
  isTerminator_of_format _ (zeta_lt P i) _ (.inr (.inl rfl)) (formatOf_of_decode_twoReg P i op d a h)

theorem isTerminator_of_decode_twoRegImm (P : Program) (i : Nat) (op : TwoRegImmOp) (a b : RegIdx)
    (x : UInt64) (h : P.decode i = some (.twoRegImm op a b x)) : isTerminator (P.zeta i) = false :=
  isTerminator_of_format _ (zeta_lt P i) _ (.inr (.inr rfl))
    (formatOf_of_decode_twoRegImm P i op a b x h)

/-! ## Three-register rows (§A.5.13) -/

section three
variable (x y z : UInt64)

theorem row_add64_bv :
    (UInt64.ofNat (threeRegAlu .add64 x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec + y.toBitVec := by
  rw [row_add64]; apply BitVec.eq_of_toNat_eq; simp

end three

end Spec.Pvm
