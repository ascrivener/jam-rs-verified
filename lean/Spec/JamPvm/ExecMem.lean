import PVM.Machine
import Spec.JamPvm.Memory

/-! # Characterisation of jam-lean's memory instructions (GP v0.8.1 §A.4–A.5)

The refinement proof of `Refines/JamPvm/ExecMem.lean` uses jam-lean's `Program.exec` (on the 30
memory rows), `Program.next`, `Program.skip` and `finalState` only through these lemmas.

Each memory row's regular execution is a load (`loadMut`) or a store (`storeMut`) of `n` octets at a
raw index `addr` (a natural number, possibly $\ge 2^{64}$). The lemmas restate jam-lean's rows in
that form, with two normalisations:
* a store writes $\mathcal{E}_n(v)$ rather than $\mathcal{E}_n(v \bmod 2^{8n})$ (equal, `encodeLE_mod`);
* the sign-extending loads of §A.5.10, $\mathcal{Z}^{-1}_8(\mathcal{Z}_n(\dots))$, are written $\mathcal{X}_n(\dots)$
  as in §A.5.6 (equal on every loaded value, `u64_signed_eq_sext`). -/

namespace Spec.Pvm

open PVM Num

/-! ## Loads and stores -/

/-- The regular execution of a store of $\mathcal{E}_n(v)$ at raw index `addr` (GP §A.5). -/
def storeMut (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (addr n v : Nat) : Mutation :=
  { status := .cont, pc := P.next i, regs := ω, mem := μ.writeN addr (encodeLE n v),
    reads := [], writes := Exec.indices addr n }

/-- The regular execution of a load of `n` octets at raw index `addr` into register `k`, the
    value $\mathcal{E}_n^{-1}(\mu^\circlearrowleft_{addr \dots + n})$ mapped through `f` (GP §A.5). -/
def loadMut (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (k : RegIdx) (addr n : Nat)
    (f : Nat → Nat) : Mutation :=
  { status := .cont, pc := P.next i, regs := ω.set k (UInt64.ofNat (f (decodeLE (μ.readN addr n)))),
    mem := μ, reads := Exec.indices addr n, writes := [] }

/-- $\mathcal{E}_n$ reads only the low $8n$ bits. -/
theorem encodeLE_mod (n v : Nat) : encodeLE n (v % 2 ^ (8 * n)) = encodeLE n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [encodeLE_succ, encodeLE_succ]
    have h1 : v % 2 ^ (8 * (n + 1)) % 256 = v % 256 := by
      rw [show 8 * (n + 1) = 8 + 8 * n by ring, pow_add, show (2 : Nat) ^ 8 = 256 from rfl,
        Nat.mod_mul_right_mod]
    have h2 : v % 2 ^ (8 * (n + 1)) / 256 = v / 256 % 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 + 8 * n by ring, pow_add, show (2 : Nat) ^ 8 = 256 from rfl,
        Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

theorem decodeLE_lt (l : List UInt8) : decodeLE l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [decodeLE_nil]
  | cons b bs ih =>
    rw [decodeLE_cons, List.length_cons, show 8 * (bs.length + 1) = 8 + 8 * bs.length by ring, pow_add]
    have := b.toNat_lt
    omega

/-- A loaded value has `n` octets. -/
theorem decodeLE_readN_lt (μ : Memory) (a n : Nat) : decodeLE (μ.readN a n) < 2 ^ (8 * n) := by
  have := decodeLE_lt (μ.readN a n); rwa [length_readN] at this

/-- $\mathcal{Z}^{-1}_8(\mathcal{Z}_n(v)) = \mathcal{X}_n(v)$ for an `n`-octet value, `n ∈ {1, 2, 4}`. -/
theorem u64_signed_eq_sext (n v : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4) (hv : v < 2 ^ (8 * n)) :
    Exec.u64 (signed n v) = sext n v := by
  refine Eq.symm ?_
  rcases hn with rfl | rfl | rfl <;>
  · simp only [sext, Exec.u64, unsigned, signed, Nat.reduceMul, Nat.reducePow, Nat.reduceSub] at *
    rw [Nat.mod_eq_of_lt hv]
    split <;> omega

/-! ## The 30 rows -/

section Rows

variable (P : Program) (i : Nat) (ω : Regs) (μ : Memory)

/-- §A.5.4 `store_imm_*`. -/
theorem exec_twoImm (op : TwoImmOp) (x y : UInt64) :
    P.exec i (.twoImm op x y) ω μ = storeMut P i ω μ x.toNat op.width y.toNat := by
  simp only [Program.exec, storeMut, encodeLE_mod]

/-- §A.5.7 `store_imm_ind_*`. -/
theorem exec_regTwoImm (op : RegTwoImmOp) (a : RegIdx) (x y : UInt64) :
    P.exec i (.regTwoImm op a x y) ω μ =
      storeMut P i ω μ ((ω.get a).toNat + x.toNat) op.width y.toNat := by
  simp only [Program.exec, storeMut, encodeLE_mod]

variable (a : RegIdx) (x : UInt64)

theorem exec_loadU8 : P.exec i (.regImm .loadU8 a x) ω μ = loadMut P i ω μ a x.toNat 1 id := rfl
theorem exec_loadI8 : P.exec i (.regImm .loadI8 a x) ω μ = loadMut P i ω μ a x.toNat 1 (sext 1) := rfl
theorem exec_loadU16 : P.exec i (.regImm .loadU16 a x) ω μ = loadMut P i ω μ a x.toNat 2 id := rfl
theorem exec_loadI16 :
    P.exec i (.regImm .loadI16 a x) ω μ = loadMut P i ω μ a x.toNat 2 (sext 2) := rfl
theorem exec_loadU32 : P.exec i (.regImm .loadU32 a x) ω μ = loadMut P i ω μ a x.toNat 4 id := rfl
theorem exec_loadI32 :
    P.exec i (.regImm .loadI32 a x) ω μ = loadMut P i ω μ a x.toNat 4 (sext 4) := rfl
theorem exec_loadU64 : P.exec i (.regImm .loadU64 a x) ω μ = loadMut P i ω μ a x.toNat 8 id := rfl

theorem exec_storeU8 :
    P.exec i (.regImm .storeU8 a x) ω μ = storeMut P i ω μ x.toNat 1 (ω.get a).toNat := by
  simp only [Program.exec, storeMut]; rw [show 2 ^ 8 = 2 ^ (8 * 1) from rfl, encodeLE_mod]
theorem exec_storeU16 :
    P.exec i (.regImm .storeU16 a x) ω μ = storeMut P i ω μ x.toNat 2 (ω.get a).toNat := by
  simp only [Program.exec, storeMut]; rw [show 2 ^ 16 = 2 ^ (8 * 2) from rfl, encodeLE_mod]
theorem exec_storeU32 :
    P.exec i (.regImm .storeU32 a x) ω μ = storeMut P i ω μ x.toNat 4 (ω.get a).toNat := by
  simp only [Program.exec, storeMut]; rw [show 2 ^ 32 = 2 ^ (8 * 4) from rfl, encodeLE_mod]
theorem exec_storeU64 :
    P.exec i (.regImm .storeU64 a x) ω μ = storeMut P i ω μ x.toNat 8 (ω.get a).toNat := rfl

variable (b : RegIdx)

/-- The raw index $\varphi_B + \nu_X$ of §A.5.10. -/
abbrev indAddr : Nat := (ω.get b).toNat + x.toNat

theorem exec_storeIndU8 : P.exec i (.twoRegImm .storeIndU8 a b x) ω μ =
    storeMut P i ω μ (indAddr ω x b) 1 (ω.get a).toNat := by
  simp only [Program.exec, storeMut]; rw [show 2 ^ 8 = 2 ^ (8 * 1) from rfl, encodeLE_mod]
theorem exec_storeIndU16 : P.exec i (.twoRegImm .storeIndU16 a b x) ω μ =
    storeMut P i ω μ (indAddr ω x b) 2 (ω.get a).toNat := by
  simp only [Program.exec, storeMut]; rw [show 2 ^ 16 = 2 ^ (8 * 2) from rfl, encodeLE_mod]
theorem exec_storeIndU32 : P.exec i (.twoRegImm .storeIndU32 a b x) ω μ =
    storeMut P i ω μ (indAddr ω x b) 4 (ω.get a).toNat := by
  simp only [Program.exec, storeMut]; rw [show 2 ^ 32 = 2 ^ (8 * 4) from rfl, encodeLE_mod]
theorem exec_storeIndU64 : P.exec i (.twoRegImm .storeIndU64 a b x) ω μ =
    storeMut P i ω μ (indAddr ω x b) 8 (ω.get a).toNat := rfl

theorem exec_loadIndU8 : P.exec i (.twoRegImm .loadIndU8 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 1 id := rfl
theorem exec_loadIndU16 : P.exec i (.twoRegImm .loadIndU16 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 2 id := rfl
theorem exec_loadIndU32 : P.exec i (.twoRegImm .loadIndU32 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 4 id := rfl
theorem exec_loadIndU64 : P.exec i (.twoRegImm .loadIndU64 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 8 id := rfl

theorem exec_loadIndI8 : P.exec i (.twoRegImm .loadIndI8 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 1 (sext 1) := by
  simp only [Program.exec, loadMut]
  rw [u64_signed_eq_sext _ _ (by decide) (decodeLE_readN_lt _ _ _)]
theorem exec_loadIndI16 : P.exec i (.twoRegImm .loadIndI16 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 2 (sext 2) := by
  simp only [Program.exec, loadMut]
  rw [u64_signed_eq_sext _ _ (by decide) (decodeLE_readN_lt _ _ _)]
theorem exec_loadIndI32 : P.exec i (.twoRegImm .loadIndI32 a b x) ω μ =
    loadMut P i ω μ a (indAddr ω x b) 4 (sext 4) := by
  simp only [Program.exec, loadMut]
  rw [u64_signed_eq_sext _ _ (by decide) (decodeLE_readN_lt _ _ _)]

end Rows

/-! The widths of §A.5.4 and §A.5.7. -/

@[simp] theorem width_storeImmU8 : TwoImmOp.storeImmU8.width = 1 := rfl
@[simp] theorem width_storeImmU16 : TwoImmOp.storeImmU16.width = 2 := rfl
@[simp] theorem width_storeImmU32 : TwoImmOp.storeImmU32.width = 4 := rfl
@[simp] theorem width_storeImmU64 : TwoImmOp.storeImmU64.width = 8 := rfl
@[simp] theorem width_storeImmIndU8 : RegTwoImmOp.storeImmIndU8.width = 1 := rfl
@[simp] theorem width_storeImmIndU16 : RegTwoImmOp.storeImmIndU16.width = 2 := rfl
@[simp] theorem width_storeImmIndU32 : RegTwoImmOp.storeImmIndU32.width = 4 := rfl
@[simp] theorem width_storeImmIndU64 : RegTwoImmOp.storeImmIndU64.width = 8 := rfl

/-- jam-lean's memory rows: `store_imm_*` (§A.5.4), `load_*`/`store_*` (§A.5.6), `store_imm_ind_*`
    (§A.5.7), `load_ind_*`/`store_ind_*` (§A.5.10). These are the instructions of `Program.exec` that
    produce a nonempty $\mathbf{r}$ or $\mathbf{w}$ (for widths $\ge 1$). -/
def isMemRow : Instr → Bool
  | .twoImm _ _ _ => true
  | .regImm op _ _ => match op with
    | .jumpInd | .loadImm => false
    | _ => true
  | .regTwoImm _ _ _ _ => true
  | .twoRegImm op _ _ _ => match op with
    | .storeIndU8 | .storeIndU16 | .storeIndU32 | .storeIndU64 | .loadIndU8 | .loadIndI8
    | .loadIndU16 | .loadIndI16 | .loadIndU32 | .loadIndI32 | .loadIndU64 => true
    | _ => false
  | _ => false

/-! ## Readings modulo $2^{32}$ -/

theorem readN_congr (μ : Memory) {a a' : Nat} (h : a % 2 ^ 32 = a' % 2 ^ 32) (n : Nat) :
    μ.readN a n = μ.readN a' n := by
  rw [readN_eq, readN_eq]
  apply List.map_congr_left; intro k _
  rw [← read_mod μ (a + k), ← read_mod μ (a' + k), Nat.add_mod, h, ← Nat.add_mod]

theorem writeN_congr (bs : List UInt8) : ∀ (μ : Memory) {a a' : Nat}, a % 2 ^ 32 = a' % 2 ^ 32 →
    μ.writeN a bs = μ.writeN a' bs := by
  induction bs with
  | nil => intros; rfl
  | cons b bs ih =>
    intro μ a a' h
    rw [writeN_cons, writeN_cons, ← write_mod μ a, ← write_mod μ a', h]
    apply ih
    rw [Nat.add_mod, h, ← Nat.add_mod]

/-! ## Registers, the next index and the final state -/

theorem regs_get_eq (ω : Regs) (r : RegIdx) : ω.get r = ω[r] := rfl


theorem next_eq (P : Program) (i : Nat) : P.next i = i + 1 + P.skip i := rfl

theorem skip_le (P : Program) (i : Nat) : P.skip i ≤ 24 := by
  unfold Program.skip
  cases h : (List.range 24).find? (fun j => P.maskExt (i + 1 + j)) with
  | none => simp
  | some j =>
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_range] at this
    simp only [Option.getD_some]; omega

/-- $(\varepsilon^\ast, \imath^\ast, \varphi^\ast, \mu^\ast)$ once gas is charged ($\varepsilon^\varrho = \blacktriangleright$), by $\varepsilon^\mu$. -/
theorem finalState_none (i : Nat) (ω : Regs) (μ : Memory) (m : Mutation) :
    Program.finalState .cont i ω μ m none = (m.status, m.pc, m.regs, m.mem) := rfl

theorem finalState_panic (i : Nat) (ω : Regs) (μ : Memory) (m : Mutation) :
    Program.finalState .cont i ω μ m (some none) = (.panic, i, ω, μ) := rfl

theorem finalState_fault (i : Nat) (ω : Regs) (μ : Memory) (m : Mutation) (a : Nat) :
    Program.finalState .cont i ω μ m (some (some a)) = (.fault (UInt64.ofNat a), i, ω, μ) := rfl

end Spec.Pvm
