import Spec.JamPvm.Memory
import Spec.JamPvm.ExecMem
import Spec.Recomp.Step
import Spec.Recomp.AluBv

/-!
# The memory-access exception for one access, page by page (recompiler, group 2b)

Target-neutral. jam-lean's ε^μ (`memoryException`, GP eq. (A.9)) for an access of `n ≤ 4096`
octets at raw index `A`, all read or all written, is decided by at most two pages: that of
`a = A mod 2^32` and that of `(a + n − 1) mod 2^32`. If the first page is inaccessible the
exception is at `a`; otherwise, if the second is, it is at the second page's base, which is the
first octet of the access on that page. This is what the recompiler's slow path computes.

Uses jam-lean only through `Spec.Pvm.memoryException_range`, `exceptionAt` and
`accessible_of_page`.
-/

namespace Spec.Recomp

open PVM Spec.Pvm

/-- `(range n).find? q` is `some k` when `k < n` is the first index where `q` holds. -/
theorem find?_range_eq_some (q : Nat → Bool) {n k : Nat} (hk : k < n) (hq : q k = true)
    (hpre : ∀ j, j < k → q j = false) : (List.range n).find? q = some k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge k n with h | h
    · rw [ih h]; rfl
    · obtain rfl : k = n := by omega
      have : (List.range k).find? q = none := by
        rw [List.find?_eq_none]; intro j hj; simp only [List.mem_range] at hj; simp [hpre j hj]
      rw [this]; simp [hq]

theorem find?_range_eq_none (q : Nat → Bool) {n : Nat} (h : ∀ j, j < n → q j = false) :
    (List.range n).find? q = none := by
  rw [List.find?_eq_none]; intro j hj; simp only [List.mem_range] at hj; simp [h j hj]

/-- The octet at offset `k < n ≤ 4096` of an access at `a < 2^32` is on `a`'s page while it has
    not crossed the page end, and on the page of the last octet after. -/
theorem page_of_offset (a n k : Nat) (ha : a < 2 ^ 32) (hk : k < n) (hn : n ≤ 4096) :
    (a + k) % 2 ^ 32 / 4096 =
      if a % 4096 + k < 4096 then a / 4096 else (a + n - 1) % 2 ^ 32 / 4096 := by
  split <;> omega

/-- **ε^μ of one access, by its two pages.** For `0 < n ≤ 4096`, with `a = A mod 2^32` and
    `a₂ = (a + n − 1) mod 2^32` (the last octet's address):
    * the page of `a` inaccessible: the exception is at `a`;
    * else the page of `a₂` inaccessible: the exception is at that page's base;
    * else none. -/
theorem memoryException_twoPage (μ : Memory) (w : Bool) (A n : Nat) (hn0 : 0 < n)
    (hn : n ≤ 4096) :
    memoryException μ (if w then [] else Exec.indices A n) (if w then Exec.indices A n else []) =
      if accessible μ w (A % 2 ^ 32) = false then exceptionAt (A % 2 ^ 32)
      else if accessible μ w ((A % 2 ^ 32 + n - 1) % 2 ^ 32) = false then
        exceptionAt (4096 * ((A % 2 ^ 32 + n - 1) % 2 ^ 32 / 4096))
      else none := by
  rw [memoryException_range]
  generalize ha' : A % 2 ^ 32 = a
  have ha : a < 2 ^ 32 := ha' ▸ Nat.mod_lt _ (by decide)
  have hAk : ∀ k, (A + k) % 2 ^ 32 = (a + k) % 2 ^ 32 := fun k => by
    rw [← ha']; omega
  simp only [hAk]
  -- accessibility of offset k is that of one of the two pages
  have hacc : ∀ k, k < n → accessible μ w ((a + k) % 2 ^ 32) =
      if a % 4096 + k < 4096 then accessible μ w a
      else accessible μ w ((a + n - 1) % 2 ^ 32) := by
    intro k hk
    have hp := page_of_offset a n k ha hk hn
    split
    · exact accessible_of_page μ w (by rw [hp, if_pos ‹_›])
    · exact accessible_of_page μ w (by rw [hp, if_neg ‹_›])
  by_cases h1 : accessible μ w a = false
  · -- the first offset is bad
    rw [find?_range_eq_some _ hn0 (by rw [hacc 0 hn0, if_pos (by omega), h1]; rfl)
      (fun j hj => absurd hj (by omega))]
    simp only [h1, if_true, Nat.add_zero]
    rw [Nat.mod_eq_of_lt ha]
  · simp only [h1]
    have h1' : accessible μ w a = true := by simpa using h1
    by_cases h2 : accessible μ w ((a + n - 1) % 2 ^ 32) = false
    · -- the first bad offset is the first octet on the second page
      have hcross : 4096 ≤ a % 4096 + (n - 1) := by
        by_contra hc
        have := hacc (n - 1) (by omega)
        rw [if_pos (by omega), h1', show a + (n - 1) = a + n - 1 by omega, h2] at this
        exact absurd this (by decide)
      have hk0 : 4096 - a % 4096 < n := by omega
      rw [find?_range_eq_some _ hk0 ?_ ?_]
      · simp only [h2, if_true]
        congr 1
        omega
      · rw [hacc _ hk0, if_neg (by omega), h2]; rfl
      · intro j hj; rw [hacc j (by omega), if_pos (by omega), h1']; rfl
    · have h2' : accessible μ w ((a + n - 1) % 2 ^ 32) = true := by simpa using h2
      simp only [h2]
      have hnone := find?_range_eq_none (fun k => !accessible μ w ((a + k) % 2 ^ 32)) (n := n)
        (fun j hj => by rw [hacc j hj]; split <;> simp only [h1', h2', Bool.not_true])
      rw [hnone]; simp

/-! ## One access, and the gas-free step of a memory row -/

/-- jam-lean's ε^μ (GP eq. (A.9)) for one access of `n` octets at raw index `A`, read
    (`w = false`) or written (`w = true`): `none` (▸), `some none` (☇), `some (some p)` (F at p). -/
def accessExc (μ : Memory) (w : Bool) (A n : Nat) : Option (Option Nat) :=
  memoryException μ (if w then [] else Exec.indices A n) (if w then Exec.indices A n else [])

/-- ε^μ of an access depends on the raw index only mod 2^32. -/
theorem accessExc_mod (μ : Memory) (w : Bool) (A n : Nat) :
    accessExc μ w A n = accessExc μ w (A % 2 ^ 32) n := by
  unfold accessExc
  rw [memoryException_range, memoryException_range]
  have : ∀ k, (A + k) % 2 ^ 32 = (A % 2 ^ 32 + k) % 2 ^ 32 := fun k => by omega
  simp only [this]

/-- `accessExc` by the two pages (`memoryException_twoPage`). -/
theorem accessExc_twoPage (μ : Memory) (w : Bool) (A n : Nat) (hn0 : 0 < n) (hn : n ≤ 4096) :
    accessExc μ w A n =
      if accessible μ w (A % 2 ^ 32) = false then exceptionAt (A % 2 ^ 32)
      else if accessible μ w ((A % 2 ^ 32 + n - 1) % 2 ^ 32) = false then
        exceptionAt (4096 * ((A % 2 ^ 32 + n - 1) % 2 ^ 32 / 4096))
      else none :=
  memoryException_twoPage μ w A n hn0 hn

/-- **The gas-free step of a load row** (`P.exec` is `loadMut … k A n f`). -/
theorem freeStep_load {P : Program} {i : Nat} {ω : Regs} {μ : Memory} {ins : Instr}
    {k : RegIdx} {A n : Nat} {f : Nat → Nat} (hd : P.decode i = some ins)
    (he : P.exec i ins ω μ = Spec.Pvm.loadMut P i ω μ k A n f) :
    P.freeStep i ω μ = match accessExc μ false A n with
      | none => (.cont, P.next i, ω.set k (UInt64.ofNat (f (Num.decodeLE (μ.readN A n)))), μ)
      | some none => (.panic, i, ω, μ)
      | some (some p) => (.fault (UInt64.ofNat p), i, ω, μ) := by
  rw [freeStep_eq, hd, Option.getD_some, he]
  unfold accessExc
  simp only [Bool.false_eq_true, if_false]
  rcases h : memoryException μ (Spec.Pvm.loadMut P i ω μ k A n f).reads
    (Spec.Pvm.loadMut P i ω μ k A n f).writes with _ | _ | p <;>
    simp only [Spec.Pvm.loadMut] at h <;> simp only [h, Spec.Pvm.finalState_none,
      Spec.Pvm.finalState_panic, Spec.Pvm.finalState_fault, Spec.Pvm.loadMut]

/-- **The gas-free step of a store row** (`P.exec` is `storeMut … A n v`). -/
theorem freeStep_store {P : Program} {i : Nat} {ω : Regs} {μ : Memory} {ins : Instr}
    {A n v : Nat} (hd : P.decode i = some ins)
    (he : P.exec i ins ω μ = Spec.Pvm.storeMut P i ω μ A n v) :
    P.freeStep i ω μ = match accessExc μ true A n with
      | none => (.cont, P.next i, ω, μ.writeN A (Num.encodeLE n v))
      | some none => (.panic, i, ω, μ)
      | some (some p) => (.fault (UInt64.ofNat p), i, ω, μ) := by
  rw [freeStep_eq, hd, Option.getD_some, he]
  unfold accessExc
  simp only [if_true]
  rcases h : memoryException μ (Spec.Pvm.storeMut P i ω μ A n v).reads
    (Spec.Pvm.storeMut P i ω μ A n v).writes with _ | _ | p <;>
    simp only [Spec.Pvm.storeMut] at h <;> simp only [h, Spec.Pvm.finalState_none,
      Spec.Pvm.finalState_panic, Spec.Pvm.finalState_fault, Spec.Pvm.storeMut]

/-! ## The 30 memory rows as one access each -/

/-- What a memory row does with the octets it touches: load into `dst` (sign-extended when
    `signed`), or store register `src`, or store the immediate `v`. -/
inductive AccKind where
  | load (dst : RegIdx) (signed : Bool)
  | storeReg (src : RegIdx)
  | storeImm (v : UInt64)

/-- One access: raw index `φ_base + off` (`off` alone when there is no base), `n` octets. -/
structure Acc where
  base : Option RegIdx
  off : UInt64
  n : Nat
  kind : AccKind

/-- The raw index of the access in registers `ω`. -/
def Acc.addr (acc : Acc) (ω : Regs) : Nat :=
  (match acc.base with | some b => (ω.get b).toNat | none => 0) + acc.off.toNat

/-- Whether the access writes. -/
def Acc.w (acc : Acc) : Bool :=
  match acc.kind with | .load _ _ => false | _ => true

/-- The access of each of jam-lean's 30 memory rows (§A.5.4, §A.5.6, §A.5.7, §A.5.10). -/
def accOf : Instr → Option Acc
  | .twoImm op x y => some ⟨none, x, op.width, .storeImm y⟩
  | .regImm op a x => match op with
    | .loadU8 => some ⟨none, x, 1, .load a false⟩
    | .loadI8 => some ⟨none, x, 1, .load a true⟩
    | .loadU16 => some ⟨none, x, 2, .load a false⟩
    | .loadI16 => some ⟨none, x, 2, .load a true⟩
    | .loadU32 => some ⟨none, x, 4, .load a false⟩
    | .loadI32 => some ⟨none, x, 4, .load a true⟩
    | .loadU64 => some ⟨none, x, 8, .load a false⟩
    | .storeU8 => some ⟨none, x, 1, .storeReg a⟩
    | .storeU16 => some ⟨none, x, 2, .storeReg a⟩
    | .storeU32 => some ⟨none, x, 4, .storeReg a⟩
    | .storeU64 => some ⟨none, x, 8, .storeReg a⟩
    | _ => none
  | .regTwoImm op a x y => some ⟨some a, x, op.width, .storeImm y⟩
  | .twoRegImm op a b x => match op with
    | .storeIndU8 => some ⟨some b, x, 1, .storeReg a⟩
    | .storeIndU16 => some ⟨some b, x, 2, .storeReg a⟩
    | .storeIndU32 => some ⟨some b, x, 4, .storeReg a⟩
    | .storeIndU64 => some ⟨some b, x, 8, .storeReg a⟩
    | .loadIndU8 => some ⟨some b, x, 1, .load a false⟩
    | .loadIndI8 => some ⟨some b, x, 1, .load a true⟩
    | .loadIndU16 => some ⟨some b, x, 2, .load a false⟩
    | .loadIndI16 => some ⟨some b, x, 2, .load a true⟩
    | .loadIndU32 => some ⟨some b, x, 4, .load a false⟩
    | .loadIndI32 => some ⟨some b, x, 4, .load a true⟩
    | .loadIndU64 => some ⟨some b, x, 8, .load a false⟩
    | _ => none
  | _ => none

/-- `accOf` describes exactly jam-lean's memory rows. -/
theorem accOf_isSome (ins : Instr) : (accOf ins).isSome = Spec.Pvm.isMemRow ins := by
  cases ins <;> (try rfl) <;>
    first
    | (rename_i op _ _; cases op <;> rfl)
    | (rename_i op _ _ _; cases op <;> rfl)

theorem twoImm_width (op : TwoImmOp) :
    op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8 := by cases op <;> decide

theorem regTwoImm_width (op : RegTwoImmOp) :
    op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8 := by cases op <;> decide

/-- Every access is of 1, 2, 4 or 8 octets. -/
theorem accOf_n {ins : Instr} {acc : Acc} (h : accOf ins = some acc) :
    acc.n = 1 ∨ acc.n = 2 ∨ acc.n = 4 ∨ acc.n = 8 := by
  unfold accOf at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;>
    first
    | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl)
    | exact twoImm_width _ | exact regTwoImm_width _

/-- **Each memory row is its access**: `P.exec` is `loadMut` or `storeMut` at `acc.addr ω`. -/
theorem exec_of_accOf (P : Program) (i : Nat) (ω : Regs) (μ : Memory) {ins : Instr} {acc : Acc}
    (h : accOf ins = some acc) :
    P.exec i ins ω μ = match acc.kind with
      | .load d sg => Spec.Pvm.loadMut P i ω μ d (acc.addr ω) acc.n
          (if sg then Num.sext acc.n else id)
      | .storeReg a => Spec.Pvm.storeMut P i ω μ (acc.addr ω) acc.n (ω.get a).toNat
      | .storeImm v => Spec.Pvm.storeMut P i ω μ (acc.addr ω) acc.n v.toNat := by
  unfold accOf at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;>
    simp only [Acc.addr, Nat.zero_add, Bool.false_eq_true, if_false, if_true,
      Spec.Pvm.exec_twoImm, Spec.Pvm.exec_regTwoImm,
      Spec.Pvm.exec_loadU8, Spec.Pvm.exec_loadI8, Spec.Pvm.exec_loadU16, Spec.Pvm.exec_loadI16,
      Spec.Pvm.exec_loadU32, Spec.Pvm.exec_loadI32, Spec.Pvm.exec_loadU64,
      Spec.Pvm.exec_storeU8, Spec.Pvm.exec_storeU16, Spec.Pvm.exec_storeU32, Spec.Pvm.exec_storeU64,
      Spec.Pvm.exec_storeIndU8, Spec.Pvm.exec_storeIndU16, Spec.Pvm.exec_storeIndU32,
      Spec.Pvm.exec_storeIndU64, Spec.Pvm.exec_loadIndU8, Spec.Pvm.exec_loadIndI8,
      Spec.Pvm.exec_loadIndU16, Spec.Pvm.exec_loadIndI16, Spec.Pvm.exec_loadIndU32,
      Spec.Pvm.exec_loadIndI32, Spec.Pvm.exec_loadIndU64]

/-- The registers and memory after the access completes. -/
def Acc.post (acc : Acc) (ω : Regs) (μ : Memory) : Regs × Memory :=
  match acc.kind with
  | .load d sg => (ω.set d (UInt64.ofNat ((if sg then Num.sext acc.n else id)
      (Num.decodeLE (μ.readN (acc.addr ω) acc.n)))), μ)
  | .storeReg a => (ω, μ.writeN (acc.addr ω) (Num.encodeLE acc.n (ω.get a).toNat))
  | .storeImm v => (ω, μ.writeN (acc.addr ω) (Num.encodeLE acc.n v.toNat))

/-- **The gas-free step of any memory row**, by ε^μ of its access. -/
theorem freeStep_of_accOf {P : Program} {i : Nat} {ω : Regs} {μ : Memory} {ins : Instr}
    {acc : Acc} (hd : P.decode i = some ins) (h : accOf ins = some acc) :
    P.freeStep i ω μ = match accessExc μ acc.w (acc.addr ω) acc.n with
      | none => (.cont, P.next i, (acc.post ω μ).1, (acc.post ω μ).2)
      | some none => (.panic, i, ω, μ)
      | some (some p) => (.fault (UInt64.ofNat p), i, ω, μ) := by
  have he := exec_of_accOf P i ω μ h
  unfold Acc.post Acc.w
  split at he <;> rename_i hk <;> simp only [hk] <;>
    first | rw [freeStep_load hd he] | rw [freeStep_store hd he]

/-! ## Memory rows do not end a block -/

/-- The check, per opcode: every memory-row opcode is a non-terminator. -/
def memOpcodeOK (n : Nat) : Bool :=
  (match TwoImmOp.ofOpcode? n with | some _ => !isTerminator n | none => true) &&
  (match RegImmOp.ofOpcode? n with
    | some o => !Spec.Pvm.isMemRow (.regImm o 0 0) || !isTerminator n
    | none => true) &&
  (match RegTwoImmOp.ofOpcode? n with | some _ => !isTerminator n | none => true) &&
  (match TwoRegImmOp.ofOpcode? n with
    | some o => !Spec.Pvm.isMemRow (.twoRegImm o 0 0 0) || !isTerminator n
    | none => true)

theorem memOpcodeOK_all : ∀ n, n < 256 → memOpcodeOK n = true := by decide +kernel

/-- **A memory row is not a terminator** (ζ_ı ∉ T), so it continues at `next ı` with ϱ̃ = ⊤. -/
theorem isTerminator_of_memRow (P : Program) (i : Nat) {ins : Instr}
    (hd : P.decode i = some ins) (hm : Spec.Pvm.isMemRow ins = true) :
    isTerminator (P.zeta i) = false := by
  have hk := memOpcodeOK_all (P.zeta i) (Spec.Pvm.zeta_lt P i)
  unfold memOpcodeOK at hk
  unfold Program.decode at hd
  dsimp only at hd
  split at hd
  · simp at hd
  all_goals
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨o, ho, rfl⟩ := hd
    first
    | (simp [Spec.Pvm.isMemRow] at hm; done)
    | (simp only [ho] at hk; cases o <;> simp_all [Spec.Pvm.isMemRow])

/-! ## Loaded values as bit-vectors -/

/-- GP's 𝒳ₙ of an `n`-octet value (`n ∈ {1, 2, 4}`) is `signExtend 64` of its low `8n` bits. -/
theorem sext_bv (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4) (v : Nat) :
    (UInt64.ofNat (Num.sext n v)).toBitVec = BitVec.signExtend 64 (BitVec.ofNat (8 * n) v) := by
  rw [Spec.Pvm.toBitVec_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Num.sext]
  have h := Nat.mod_lt v (Nat.two_pow_pos (8 * n))
  rcases hn with rfl | rfl | rfl <;> norm_num at h ⊢ <;>
    split <;> rename_i hm <;> (try simp only [decide_eq_true_eq, not_le] at hm) <;> omega

/-- An unsigned loaded value as a bit-vector. -/
theorem ofNat_bv_lt (v : Nat) (h : v < 2 ^ 64) : (UInt64.ofNat v).toBitVec = BitVec.ofNat 64 v :=
  Spec.Pvm.toBitVec_ofNat v

/-- Signed loads are of 1, 2 or 4 octets. -/
theorem accOf_signed {ins : Instr} {acc : Acc} (h : accOf ins = some acc) {d : RegIdx}
    (hk : acc.kind = .load d true) : acc.n = 1 ∨ acc.n = 2 ∨ acc.n = 4 := by
  unfold accOf at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp_all

/-! ## Writing octet by octet -/

theorem length_encodeLE (j x : Nat) : (Num.encodeLE j x).length = j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Spec.Pvm.encodeLE_succ, List.length_cons, ih]

/-- ℰ_{j+1}(x) is ℰ_j(x) followed by octet `j` of x. -/
theorem encodeLE_succ_right (j x : Nat) :
    Num.encodeLE (j + 1) x = Num.encodeLE j x ++ [UInt8.ofNat (x / 256 ^ j % 256)] := by
  induction j generalizing x with
  | zero => simp [Spec.Pvm.encodeLE_succ, Spec.Pvm.encodeLE_zero]
  | succ j ih =>
    rw [Spec.Pvm.encodeLE_succ, ih, Spec.Pvm.encodeLE_succ, List.cons_append, Nat.div_div_eq_div_mul,
      ← Nat.pow_succ']

theorem writeN_append (μ : Memory) (a : Nat) (bs cs : List UInt8) :
    μ.writeN a (bs ++ cs) = (μ.writeN a bs).writeN (a + bs.length) cs := by
  induction bs generalizing μ a with
  | nil => simp [Spec.Pvm.writeN_nil]
  | cons b bs ih =>
    rw [List.cons_append, Spec.Pvm.writeN_cons, Spec.Pvm.writeN_cons, ih, List.length_cons]
    congr 1; omega

end Spec.Recomp
