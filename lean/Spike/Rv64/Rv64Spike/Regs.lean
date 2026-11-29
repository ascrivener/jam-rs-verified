import LeanRV64D

/-! A view of the Sail model's integer register file `x1 … x31` as `Fin 31 → BitVec 64`
(`x(k+1)` for `k : Fin 31`; `x0` is hard-wired to zero and never mapped), and what the model's own
accessors `rX_bits` / `wX_bits` do on it under lean-sail's sequential interpreter
(`interpretSailEffects`, which runs the model's effect tree against a register map and a byte map). -/

namespace Rv64Spike

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem PreSail

/-- The Sail register holding `x(k+1)`. -/
def xreg : Fin 31 → Register
  | ⟨0, _⟩ => .x1
  | ⟨1, _⟩ => .x2
  | ⟨2, _⟩ => .x3
  | ⟨3, _⟩ => .x4
  | ⟨4, _⟩ => .x5
  | ⟨5, _⟩ => .x6
  | ⟨6, _⟩ => .x7
  | ⟨7, _⟩ => .x8
  | ⟨8, _⟩ => .x9
  | ⟨9, _⟩ => .x10
  | ⟨10, _⟩ => .x11
  | ⟨11, _⟩ => .x12
  | ⟨12, _⟩ => .x13
  | ⟨13, _⟩ => .x14
  | ⟨14, _⟩ => .x15
  | ⟨15, _⟩ => .x16
  | ⟨16, _⟩ => .x17
  | ⟨17, _⟩ => .x18
  | ⟨18, _⟩ => .x19
  | ⟨19, _⟩ => .x20
  | ⟨20, _⟩ => .x21
  | ⟨21, _⟩ => .x22
  | ⟨22, _⟩ => .x23
  | ⟨23, _⟩ => .x24
  | ⟨24, _⟩ => .x25
  | ⟨25, _⟩ => .x26
  | ⟨26, _⟩ => .x27
  | ⟨27, _⟩ => .x28
  | ⟨28, _⟩ => .x29
  | ⟨29, _⟩ => .x30
  | ⟨30, _⟩ => .x31
  | ⟨_ + 31, h⟩ => absurd h (by omega)

/-- Every `x(k+1)` holds 64 bits. -/
theorem xreg_type (k : Fin 31) : RegisterType (xreg k) = BitVec 64 := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨_ + 31, h⟩ => exact absurd h (by omega)

/-- Left inverse of `xreg`. -/
def xidx : Register → Option (Fin 31)
  | .x1 => some 0
  | .x2 => some 1
  | .x3 => some 2
  | .x4 => some 3
  | .x5 => some 4
  | .x6 => some 5
  | .x7 => some 6
  | .x8 => some 7
  | .x9 => some 8
  | .x10 => some 9
  | .x11 => some 10
  | .x12 => some 11
  | .x13 => some 12
  | .x14 => some 13
  | .x15 => some 14
  | .x16 => some 15
  | .x17 => some 16
  | .x18 => some 17
  | .x19 => some 18
  | .x20 => some 19
  | .x21 => some 20
  | .x22 => some 21
  | .x23 => some 22
  | .x24 => some 23
  | .x25 => some 24
  | .x26 => some 25
  | .x27 => some 26
  | .x28 => some 27
  | .x29 => some 28
  | .x30 => some 29
  | .x31 => some 30
  | _ => none

theorem xidx_xreg (k : Fin 31) : xidx (xreg k) = some k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨_ + 31, h⟩ => exact absurd h (by omega)

theorem xreg_injective : Function.Injective xreg := fun a b h => by
  have := congrArg xidx h
  rwa [xidx_xreg, xidx_xreg, Option.some.injEq] at this

/-- The model's register index for `x(k+1)`. -/
def ridx (k : Fin 31) : regidx := .Regidx (BitVec.ofNat 5 (k.val + 1))

/-- The sequential interpreter's state. -/
abbrev State := SequentialState RegisterType

/-- The value of `x(k+1)` in a state (`none` if the register is absent from the map). -/
def getX (s : State) (k : Fin 31) : Option (BitVec 64) :=
  (s.regs.get? (xreg k)).map (cast (xreg_type k))

/-- `s` with `x(k+1)` set to `v`; nothing else changes. -/
def setX (s : State) (k : Fin 31) (v : BitVec 64) : State :=
  { s with regs := s.regs.insert (xreg k) (cast (xreg_type k).symm v) }

theorem getX_setX (s : State) (k j : Fin 31) (v : BitVec 64) :
    getX (setX s k v) j = if j = k then some v else getX s j := by
  unfold getX setX
  rw [Std.ExtDHashMap.get?_insert]
  by_cases h : j = k
  · subst h; simp
  · have : ¬ (xreg k == xreg j) = true := by
      simpa using fun e => h (xreg_injective e).symm
    simp [this, h]

/-- Unfold one register access down to the interpreter's register map. -/
macro "reg_tac" s:ident r:ident : tactic => `(tactic| (
  simp only [getX, setX, xreg, ridx, rX_bits, rX, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat,
    Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast, LeanRV64D.readReg, PreSail.readReg,
    LeanRV64D.writeReg, PreSail.writeReg, regval_from_reg, regval_into_reg, interpretSailEffects, bind,
    FreeM.bind, FreeM.liftM, interpretInstructionEffect, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get]
  generalize ($s).regs.get? $r = o
  cases o <;> rfl))

/-- Reading `x(k+1)` through the model's `rX_bits`. -/
theorem interp_rX (s : State) (k : Fin 31) :
    interpretSailEffects (rX_bits (ridx k)) s =
      match getX s k with
      | some v => .ok v s
      | none => .error .Unreachable s := by
  match k with
  | ⟨0, _⟩ => reg_tac s Register.x1
  | ⟨1, _⟩ => reg_tac s Register.x2
  | ⟨2, _⟩ => reg_tac s Register.x3
  | ⟨3, _⟩ => reg_tac s Register.x4
  | ⟨4, _⟩ => reg_tac s Register.x5
  | ⟨5, _⟩ => reg_tac s Register.x6
  | ⟨6, _⟩ => reg_tac s Register.x7
  | ⟨7, _⟩ => reg_tac s Register.x8
  | ⟨8, _⟩ => reg_tac s Register.x9
  | ⟨9, _⟩ => reg_tac s Register.x10
  | ⟨10, _⟩ => reg_tac s Register.x11
  | ⟨11, _⟩ => reg_tac s Register.x12
  | ⟨12, _⟩ => reg_tac s Register.x13
  | ⟨13, _⟩ => reg_tac s Register.x14
  | ⟨14, _⟩ => reg_tac s Register.x15
  | ⟨15, _⟩ => reg_tac s Register.x16
  | ⟨16, _⟩ => reg_tac s Register.x17
  | ⟨17, _⟩ => reg_tac s Register.x18
  | ⟨18, _⟩ => reg_tac s Register.x19
  | ⟨19, _⟩ => reg_tac s Register.x20
  | ⟨20, _⟩ => reg_tac s Register.x21
  | ⟨21, _⟩ => reg_tac s Register.x22
  | ⟨22, _⟩ => reg_tac s Register.x23
  | ⟨23, _⟩ => reg_tac s Register.x24
  | ⟨24, _⟩ => reg_tac s Register.x25
  | ⟨25, _⟩ => reg_tac s Register.x26
  | ⟨26, _⟩ => reg_tac s Register.x27
  | ⟨27, _⟩ => reg_tac s Register.x28
  | ⟨28, _⟩ => reg_tac s Register.x29
  | ⟨29, _⟩ => reg_tac s Register.x30
  | ⟨30, _⟩ => reg_tac s Register.x31
  | ⟨_ + 31, h⟩ => exact absurd h (by omega)

/-- Writing `x(k+1)` through the model's `wX_bits`. -/
theorem interp_wX (s : State) (k : Fin 31) (v : BitVec 64) :
    interpretSailEffects (wX_bits (ridx k) v) s = .ok () (setX s k v) := by
  match k with
  | ⟨0, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨1, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨2, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨3, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨4, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨5, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨6, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨7, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨8, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨9, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨10, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨11, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨12, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨13, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨14, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨15, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨16, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨17, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨18, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨19, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨20, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨21, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨22, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨23, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨24, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨25, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨26, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨27, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨28, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨29, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨30, _⟩ => simp only [setX, xreg, ridx, wX_bits, wX, BitVec.toNatInt, BitVec.reduceToNat, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.toNat_natCast] <;> rfl
  | ⟨_ + 31, h⟩ => exact absurd h (by omega)

end Rv64Spike
