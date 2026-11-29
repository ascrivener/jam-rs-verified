import Rv64Spike.Regs

/-! The emitted instruction word for RV64 `add rd, rs1, rs2`, and what the Sail model's decoder
makes of it. The decoder (`encdec_backwards`, about 31k lines of generated Lean) tries its clauses
in order; `add` is the eleventh. -/

namespace Rv64Spike

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem PreSail

/-- The 32-bit encoding of `add rd, rs1, rs2`: R-type, funct7 `0000000`, funct3 `000`, opcode
    `OP` = `0110011` (RISC-V Unprivileged ISA, RV32I "Integer Register-Register Operations"). -/
def encAdd (rd rs1 rs2 : BitVec 5) : BitVec (7 + 5 + 5 + 3 + 5 + 7) :=
  0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0b0110011#7

/-! ### Bit-level facts about the word -/

/-- Compare bit-vectors bit by bit. -/
theorem beq_bits {n : Nat} (x c : BitVec n) :
    (x == c) = (List.range n).all (fun j => x.getLsbD j == c.getLsbD j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro rfl; simp
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj; simpa using h j hj

theorem getLsbD_extract {w : Nat} (x : BitVec w) (hi lo j : Nat) :
    (Sail.BitVec.extractLsb x hi lo).getLsbD j = (decide (j < hi - lo + 1) && x.getLsbD (lo + j)) := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb']

/-- Bit `j` of the word, by field. -/
theorem encAdd_bit (rd rs1 rs2 : BitVec 5) (j : Nat) :
    (encAdd rd rs1 rs2).getLsbD j =
      if j < 7 then (51#7).getLsbD j else if j < 12 then rd.getLsbD (j - 7) else if j < 15 then false
      else if j < 20 then rs1.getLsbD (j - 15) else if j < 25 then rs2.getLsbD (j - 20) else false := by
  simp only [encAdd, BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)
    | simp
    | (simp; omega)

/-- `p 0 && … && p (n-1)`, unrolled by `simp` only once `n` is a literal. -/
def allBits (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBits p n && p n

theorem allBits_zero (p : Nat → Bool) : allBits p 0 = true := rfl
theorem allBits_succ (p : Nat → Bool) (n : Nat) : allBits p (n + 1) = (allBits p n && p n) := rfl

theorem allBits_iff (p : Nat → Bool) (n : Nat) : allBits p n = true ↔ ∀ j < n, p j = true := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    simp only [allBits, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ j hj
      by_cases e : j = n
      · subst e; exact hn
      · exact h j (by omega)
    · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

/-- Bit `lo + j` of `x` against bit `j` of `c`; a named function so `simp` does not rewrite under a
    binder with a symbolic `j`. -/
def eqBitAt {w m : Nat} (x : BitVec w) (lo : Nat) (c : BitVec m) (j : Nat) : Bool :=
  x.getLsbD (lo + j) == c.getLsbD j

/-- Only full applications unfold (a partial application under `allBits` stays folded). -/
theorem eqBitAt_apply {w m : Nat} (x : BitVec w) (lo : Nat) (c : BitVec m) (j : Nat) :
    eqBitAt x lo c j = (x.getLsbD (lo + j) == c.getLsbD j) := rfl

/-- A field comparison on the word, bit by bit. -/
theorem extract_beq (rd rs1 rs2 : BitVec 5) (hi lo : Nat) (c : BitVec (hi - lo + 1)) :
    (Sail.BitVec.extractLsb (encAdd rd rs1 rs2) hi lo == c) =
      allBits (eqBitAt (encAdd rd rs1 rs2) lo c) (hi - lo + 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [allBits_iff, beq_iff_eq]
  constructor
  · rintro rfl j hj
    simp only [eqBitAt, beq_iff_eq]
    rw [getLsbD_extract, decide_eq_true hj, Bool.true_and]
  · intro H
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := H j hj
    simp only [eqBitAt, beq_iff_eq] at this
    rw [getLsbD_extract, decide_eq_true hj, Bool.true_and]; exact this

theorem encAdd_beq (rd rs1 rs2 : BitVec 5) (c : BitVec 32) :
    ((encAdd rd rs1 rs2 : BitVec 32) == c) = allBits (eqBitAt (encAdd rd rs1 rs2) 0 c) 32 := by
  apply Bool.eq_iff_iff.mpr
  rw [allBits_iff, beq_iff_eq]
  constructor
  · rintro rfl j _; simp [eqBitAt]
  · intro H; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := H j hj; simpa [eqBitAt] using this

/-- Extract a field: compare bit by bit. -/
macro "field_tac" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_extract, encAdd_bit]
  simp only [Nat.reduceAdd, Nat.reduceSub] at hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp))

theorem field_op (rd rs1 rs2 : BitVec 5) :
    Sail.BitVec.extractLsb (encAdd rd rs1 rs2) 6 0 = 0b0110011#7 := by field_tac
theorem field_rs2 (rd rs1 rs2 : BitVec 5) : Sail.BitVec.extractLsb (encAdd rd rs1 rs2) 24 20 = rs2 := by
  field_tac
theorem field_rs1 (rd rs1 rs2 : BitVec 5) : Sail.BitVec.extractLsb (encAdd rd rs1 rs2) 19 15 = rs1 := by
  field_tac
theorem field_rd (rd rs1 rs2 : BitVec 5) : Sail.BitVec.extractLsb (encAdd rd rs1 rs2) 11 7 = rd := by
  field_tac

theorem extract_full (x : BitVec 5) : Sail.BitVec.extractLsb x 4 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [getLsbD_extract]; simp [hj]

/-- `add x0, x0, x2..x5` are the Zihintntl hints, so the decoder needs `rd ≠ 0`. -/
theorem rd_nonzero (rd : BitVec 5) (h : rd ≠ 0) :
    (!rd.getLsbD 0 && !rd.getLsbD 1 && !rd.getLsbD 2 && !rd.getLsbD 3 && !rd.getLsbD 4) = false := by
  apply Bool.eq_false_iff.mpr; intro hc; apply h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  match i, hi with
  | 0, _ => simpa using hc.1.1.1.1
  | 1, _ => simpa using hc.1.1.1.2
  | 2, _ => simpa using hc.1.1.2
  | 3, _ => simpa using hc.1.2
  | 4, _ => simpa using hc.2

/-! ### Monad laws for the model's free monad -/

theorem freeM_pure_bind {E : Type} [Effect E] {α β : Type} (a : α) (f : α → FreeM E β) :
    (pure a >>= f : FreeM E β) = f a := rfl

theorem freeM_bind_assoc {E : Type} [Effect E] {α β γ : Type} (x : FreeM E α) (g : α → FreeM E β)
    (f : β → FreeM E γ) : (x >>= g >>= f) = (x >>= fun a => g a >>= f) := by
  induction x with
  | pure a => rfl
  | impure eff cont ih =>
    show FreeM.impure eff (fun r => FreeM.bind (FreeM.bind (cont r) g) f) =
      FreeM.impure eff (fun r => FreeM.bind (cont r) fun a => FreeM.bind (g a) f)
    congr 1; funext r; exact ih r

theorem freeM_bind_ite {E : Type} [Effect E] {α β : Type} (c : Prop) [Decidable c] (t e : FreeM E α)
    (f : α → FreeM E β) : (ite c t e >>= f) = ite c (t >>= f) (e >>= f) := by
  by_cases h : c <;> simp [h]

open Lean Meta in
/-- At `x >>= f`, put `x` in weak head normal form without unfolding definitions (beta, `let`, and
    `match` on constructors), so that `↓freeM_pure_bind` fires before `simp` descends into `f`.
    In the decoder `f` is the rest of the clause chain; visiting it is what makes a plain `simp`
    slow. Definitional, so it adds nothing to the proof. -/
dsimproc_decl bindWhnfPre (_ >>= _) := fun e => do
  let_expr Bind.bind m inst α β x f := e | return .continue
  let x' ← whnfCore x
  -- `pure a >>= f` is `f a` by definition (for `FreeM`, whose `bind` matches on `pure`); reduce it
  -- and the `match` on the result at once.
  if x'.isAppOfArity ``Pure.pure 4 && (← whnfR m).isAppOf ``FreeM then
    return .visit (← whnfCore (f.beta #[x'.appArg!]))
  if x' == x then return .continue
  return .visit (mkAppN e.getAppFn #[m, inst, α, β, x', f])

/-- Decoding a register field (`E` is disabled, so every 5-bit field is a register). -/
theorem reg_bind {β : Type} (x : BitVec 5) (k : regidx → SailM β) :
    (encdec_reg_backwards x >>= k) = k (.Regidx x) := by
  unfold encdec_reg_backwards
  simp only [Functions.base_E_enabled, LeanRV64D.not, Bool.not_false, Bool.true_or, ite_true]
  rw [freeM_pure_bind]
  congr 2
  exact extract_full x

/-- `OP` is not `LUI`/`AUIPC` (a `match` on literal patterns, which `simp` does not decide). -/
theorem uop_matches_OP : encdec_uop_backwards_matches 0b0110011#7 = false := by
  unfold encdec_uop_backwards_matches; rfl

theorem cE_pause : currentlyEnabled .Ext_Zihintpause = pure true := by
  rw [currentlyEnabled, hartSupports]

end Rv64Spike
