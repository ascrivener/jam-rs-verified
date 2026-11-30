import BinarySpike.Trampoline
import BinarySpike.Code.PageLen
import BinarySpike.Code.CopyBytes

/-!
# `ExecBuf`'s proved helpers, over LNSym (binary spike, Phase 2)

`ExecBuf::new(code)` in `crates/jam-recomp-native` is

```
len = page_len(code.len())?          -- proved here (E1)
p   = mmap(len, RW, private|anonymous)   -- trusted (README, trusted base)
copy_bytes(p, code)                  -- proved here (E2)
mprotect(p, len, RX)                 -- trusted
__clear_cache(p, p + code.len())     -- trusted
```

* **E1** `page_len_binary`: the compiled `page_len(n)` returns, in rustc's two-register
  `Option<usize>` (tag in `x0`, 0 = `None`, 1 = `Some`; payload in `x1`), the value of the spec
  `pageLen n`: `None` for `n = 0` (`mmap` rejects a zero length) or when rounding up to a 4 KiB
  page overflows, else `n` rounded up to a multiple of 4096.
* **E2** `copy_bytes_binary`: the compiled `copy_bytes(dst, src)` (a byte loop, no `memcpy`), for
  `[dst, dst + len)` and `[src, src + len)` disjoint, reaches an AAPCS64 leaf return after which
  byte `dst + k` is the entry's byte `src + k` for every `k < len`, and every other byte and the
  code are unchanged.

The bit patterns in registers that rustc's ABI assigns to `Option<usize>` and to the slice
`&[u8]` (`x1` = pointer, `x2` = length) are part of the trusted compiler.
-/

namespace BinarySpike.ExecBuf

open BitVec

/-! ## Shared -/

/-- Reads through writes, for step side conditions. -/
local macro "efacts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    fetch_inst_of_write_mem_bytes, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceMul,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, write_pstate, write_pc, BitVec.add_zero]
    <;> (try assumption) <;> (try rfl)))

/-- The carry of `x + y` (no carry in) is set exactly when the sum wraps. -/
theorem add_c (x y : BitVec 64) :
    (AddWithCarry x y 0#1).2.c = if x.toNat + y.toNat < 2 ^ 64 then 0#1 else 1#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd,
    show BitVec.setWidth 65 0#1 = 0#65 by decide, BitVec.add_zero]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · have e : BitVec.setWidth 65 (BitVec.setWidth 64 (BitVec.setWidth 65 x + BitVec.setWidth 65 y)) =
        BitVec.setWidth 65 x + BitVec.setWidth 65 y := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
      omega
    simp [e]; omega
  · have e : BitVec.setWidth 65 (BitVec.setWidth 64 (BitVec.setWidth 65 x + BitVec.setWidth 65 y)) ≠
        BitVec.setWidth 65 x + BitVec.setWidth 65 y := by
      intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add] at this
      omega
    simp [e]; omega

/-! ## E1: `page_len` -/

section page_len
open BinarySpike.PageLen

/-- The spec of `page_len`: `None` for `0` or on overflow, else `n` rounded up to whole 4 KiB
    pages. -/
def pageLen (n : Nat) : Option Nat :=
  if n = 0 ∨ 2 ^ 64 ≤ n + 4095 then none else some ((n + 4095) / 4096 * 4096)

/-- How rustc returns an `Option<usize>`: the tag in `x0` (`0` = `None`, `1` = `Some`) and the
    payload in `x1`. -/
def resOpt (s : ArmState) : Option Nat → Prop
  | none => read_gpr 64 0#5 s = 0#64
  | some v => read_gpr 64 0#5 s = 1#64 ∧ (read_gpr 64 1#5 s).toNat = v

variable (s : ArmState)

theorem pl_0 : exec_inst i_0 s =
    w (StateField.GPR 8#5) (r (StateField.GPR 0#5) s - 1#64) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_0, exec_inst, state_simp_rules]

theorem pl_4 : exec_inst i_4 s =
    w (StateField.FLAG PFlag.V) (AddWithCarry (r (StateField.GPR 8#5) s) 4096#64 0#1).2.v
      (w (StateField.FLAG PFlag.C) (AddWithCarry (r (StateField.GPR 8#5) s) 4096#64 0#1).2.c
        (w (StateField.FLAG PFlag.Z) (AddWithCarry (r (StateField.GPR 8#5) s) 4096#64 0#1).2.z
          (w (StateField.FLAG PFlag.N) (AddWithCarry (r (StateField.GPR 8#5) s) 4096#64 0#1).2.n
            (w StateField.PC (r StateField.PC s + 4#64) s)))) := by
  simp [i_4, exec_inst, state_simp_rules]

theorem pl_8 : exec_inst i_8 s =
    w (StateField.GPR 8#5) (r (StateField.GPR 0#5) s + 4095#64) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_8, exec_inst, state_simp_rules]

theorem pl_c : exec_inst i_c s =
    w (StateField.GPR 0#5) (if r (StateField.FLAG PFlag.C) s = 1#1 then 0#64 else 1#64)
      (w StateField.PC (r StateField.PC s + 4#64) s) := by
  have h1 : (1#2 : BitVec 2).lsb 1 = 0#1 := by decide
  have h2 : (2#4 : BitVec 4).lsb 0 = 0#1 := by decide
  have h3 : (1#2 : BitVec 2).lsb 0 = 1#1 := by decide
  simp only [i_c, exec_inst, state_simp_rules, h1, h2, h3]
  by_cases hc : r (StateField.FLAG PFlag.C) s = 1#1 <;> simp [hc]

theorem pl_10 : exec_inst i_10 s =
    w (StateField.GPR 1#5) (r (StateField.GPR 8#5) s &&& 18446744073709547520#64)
      (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_10, exec_inst, state_simp_rules]

theorem pl_14 : exec_inst i_14 s = w StateField.PC (r (StateField.GPR 30#5) s) s := by
  simp [i_14, exec_inst, state_simp_rules]

end page_len

/-- Clearing the low 12 bits rounds down to a multiple of 4096. -/
theorem and_page (x : BitVec 64) :
    (x &&& 18446744073709547520#64).toNat = x.toNat / 4096 * 4096 := by
  have hm : (18446744073709547520#64 : BitVec 64) = BitVec.allOnes 64 <<< 12 := by decide
  have e : x &&& 18446744073709547520#64 = (x >>> 12) <<< 12 := by
    rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_ushiftRight]
    by_cases h : i < 12
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, Bool.true_and, hi, decide_true]
      rw [show 12 + (i - 12) = i by omega]; simp; intro; omega
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self x.toNat (2 ^ 12); omega)]

set_option hygiene false in
local macro "pstep " k:num d:ident x:ident : tactic => `(tactic| (
  apply Reaches.step
  rw [stepi_at hc $k (by decide) (by efacts) (by efacts) (by efacts) $d, $x:term]
  try simp (disch := simp) only [r_of_w_same, r_of_w_different, BitVec.add_assoc,
    BitVec.reduceAdd, w_of_w_shadow, write_pstate, write_pc, read_pc]))

/-- **E1: `page_len`, compiled.** From an AAPCS64 entry state with `n` in `x0`, the run reaches an
    AAPCS64 (leaf) return carrying `pageLen n` as rustc's `Option<usize>` (`resOpt`). -/
theorem page_len_binary (e : BitVec 64) (s : ArmState) (n : BitVec 64)
    (hc : WordsAt s e PageLen.words) (herr : read_err s = StateError.None) (hpc : read_pc s = e)
    (hx0 : read_gpr 64 0#5 s = n) :
    Reaches s (fun s' => Returns s s' 0 ∧ resOpt s' (pageLen n.toNat)) := by
  simp only [read_gpr, BitVec.setWidth_eq] at hx0
  have hpc' : r StateField.PC s = e := hpc
  have herr' : r StateField.ERR s = StateError.None := herr
  subst hpc'
  pstep 0 PageLen.dec_0 pl_0
  pstep 1 PageLen.dec_4 pl_4
  pstep 2 PageLen.dec_8 pl_8
  pstep 3 PageLen.dec_c pl_c
  pstep 4 PageLen.dec_10 pl_10
  pstep 5 PageLen.dec_14 pl_14
  apply Reaches.here
  refine ⟨Returns.leaf (by efacts) (by efacts) (fun k hk => ?_) (fun a => by efacts)
    (fun a => by simp only [read_mem_of_w]), ?_⟩
  · have h0 : k ≠ 0#5 := by intro e; subst e; simp at hk
    have h1 : k ≠ 1#5 := by intro e; subst e; simp at hk
    have h8 : k ≠ 8#5 := by intro e; subst e; simp at hk
    simp (disch := simp [h0, h1, h8]) only [read_gpr, r_of_w_different]
  simp only [add_c, hx0, resOpt, read_gpr, BitVec.setWidth_eq]
  simp (disch := simp) only [r_of_w_same, r_of_w_different]
  have hn := n.isLt
  unfold pageLen
  by_cases h0 : n.toNat = 0
  · have : n = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    subst this
    simp
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  by_cases hov : 2 ^ 64 ≤ n.toNat + 4095
  · have c : ¬ (n - 1#64).toNat + (4096#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [hsub, h4096]; omega
    simp only [c, h0, hov, or_true, ite_true, ite_false]
  · have c : (n - 1#64).toNat + (4096#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [hsub, h4096]; omega
    simp only [c, h0, hov, or_false, ite_true, ite_false, and_page]
    refine ⟨by rw [if_neg (by decide)], ?_⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl

/-! ## E2: `copy_bytes` -/

section copy_bytes
open BinarySpike.CopyBytes

variable (s : ArmState)

theorem cb_0 : exec_inst i_0 s =
    w StateField.PC (if r (StateField.GPR 2#5) s = 0#64 then r StateField.PC s + 24#64
      else r StateField.PC s + 4#64) s := by
  simp [i_0, exec_inst, state_simp_rules]

theorem cb_4 : exec_inst i_4 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 1#5) (r (StateField.GPR 1#5) s + 1#64)
        (w (StateField.GPR 8#5) (setWidth 64 (read_mem_bytes 1 (r (StateField.GPR 1#5) s) s)) s)) := by
  simp [i_4, exec_inst, state_simp_rules, BitVec.lsb]

theorem cb_8 : exec_inst i_8 s =
    w (StateField.GPR 2#5) (r (StateField.GPR 2#5) s - 1#64)
      (w (StateField.FLAG PFlag.V) (AddWithCarry (r (StateField.GPR 2#5) s) (~~~1#64) 1#1).2.v
        (w (StateField.FLAG PFlag.C) (AddWithCarry (r (StateField.GPR 2#5) s) (~~~1#64) 1#1).2.c
          (w (StateField.FLAG PFlag.Z)
              (if r (StateField.GPR 2#5) s = 1#64 then 1#1 else 0#1)
            (w (StateField.FLAG PFlag.N) (AddWithCarry (r (StateField.GPR 2#5) s) (~~~1#64) 1#1).2.n
              (w StateField.PC (r StateField.PC s + 4#64) s))))) := by
  rw [← PVMLemmas.cmp_z]
  simp [i_8, exec_inst, state_simp_rules]

theorem cb_c : exec_inst i_c s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 1 (r (StateField.GPR 0#5) s) (setWidth 8 (r (StateField.GPR 8#5) s)) s) := by
  simp [i_c, exec_inst, state_simp_rules, BitVec.lsb]

theorem cb_10 : exec_inst i_10 s =
    w (StateField.GPR 0#5) (r (StateField.GPR 0#5) s + 1#64) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_10, exec_inst, state_simp_rules]

theorem cb_14 : exec_inst i_14 s =
    w StateField.PC (if r (StateField.FLAG PFlag.Z) s = 1#1 then r StateField.PC s + 4#64
      else r StateField.PC s + 18446744073709551600#64) s := by
  have h : (1#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp only [i_14, exec_inst, state_simp_rules, h]
  by_cases hz : r (StateField.FLAG PFlag.Z) s = 1#1 <;> simp [hz]

theorem cb_18 : exec_inst i_18 s = w StateField.PC (r (StateField.GPR 30#5) s) s := by
  simp [i_18, exec_inst, state_simp_rules]

end copy_bytes

/-- A one-byte store. -/
theorem read_mem_wmb1 (x a : BitVec 64) (v : BitVec (1 * 8)) (s : ArmState) :
    read_mem x (write_mem_bytes 1 a v s) = if x = a then v.extractLsb' 0 8 else read_mem x s := by
  by_cases h : x = a
  · subst h
    have := PVMLemmas.read_mem_write_mem_bytes_eq 1 0 x v s (by omega) (by decide)
    simpa using this
  · rw [if_neg h, PVMLemmas.read_mem_write_mem_bytes_ne]
    have : (x - a).toNat ≠ 0 := by
      intro e; apply h; have := BitVec.eq_of_toNat_eq (x := x - a) (y := 0#64) (by simpa using e)
      simpa using congrArg (· + a) this
    omega

/-- `ldrb` then `strb` moves the byte unchanged. -/
theorem byte_rt (a : BitVec 64) (S : ArmState) :
    (setWidth 8 (setWidth 64 (read_mem_bytes 1 a S)) : BitVec (1 * 8)).extractLsb' 0 8 =
      read_mem a S := by
  apply BitVec.eq_of_toNat_eq
  have h1 := PVMLemmas.read_mem_bytes_one a S
  have h2 := (read_mem a S).isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero] at h1 ⊢
  omega

/-- `x` is none of the `n` bytes from `a`. -/
def Outside (x a : BitVec 64) (n : Nat) : Prop := ∀ k, k < n → x ≠ a + BitVec.ofNat 64 k

/-- The state after `copy_bytes(dst, src[..len])` returns, from the entry state `s₀`: an AAPCS64
    leaf return (no error, pc = the entry `x30`, `x19`–`x31` as at entry, code unchanged) with
    byte `dst + k` equal to the entry's byte `src + k` for `k < len`, and every byte outside
    `[dst, dst + len)` as at entry. -/
structure Copied (s₀ s : ArmState) (dst src : BitVec 64) (len : Nat) : Prop where
  err : read_err s = StateError.None
  pc : read_pc s = read_gpr 64 30#5 s₀
  gpr : ∀ k : BitVec 5, 19 ≤ k.toNat → read_gpr 64 k s = read_gpr 64 k s₀
  code : ∀ a, fetch_inst a s = fetch_inst a s₀
  copied : ∀ k, k < len → read_mem (dst + BitVec.ofNat 64 k) s = read_mem (src + BitVec.ofNat 64 k) s₀
  rest : ∀ a, Outside a dst len → read_mem a s = read_mem a s₀

/-- The loop invariant at the loop head (`e + 4`) after `i` bytes. -/
structure Inv (e : BitVec 64) (s₀ S : ArmState) (dst src : BitVec 64) (len i : Nat) : Prop where
  err : r StateField.ERR S = StateError.None
  pc : r StateField.PC S = e + 4#64
  x0 : r (StateField.GPR 0#5) S = dst + BitVec.ofNat 64 i
  x1 : r (StateField.GPR 1#5) S = src + BitVec.ofNat 64 i
  x2 : r (StateField.GPR 2#5) S = BitVec.ofNat 64 (len - i)
  gpr : ∀ k : BitVec 5, 19 ≤ k.toNat → r (StateField.GPR k) S = r (StateField.GPR k) s₀
  code : ∀ a, fetch_inst a S = fetch_inst a s₀
  copied : ∀ k, k < i → read_mem (dst + BitVec.ofNat 64 k) S = read_mem (src + BitVec.ofNat 64 k) s₀
  rest : ∀ a, Outside a dst i → read_mem a S = read_mem a s₀

set_option hygiene false in
local macro "cfacts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    fetch_inst_of_write_mem_bytes, r_of_write_mem_bytes, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceMul, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, hI.err, hI.pc, hI.code]
    <;> (try assumption) <;> (try rfl)))

set_option hygiene false in
local macro "cstep " k:num d:ident x:ident : tactic => `(tactic| (
  apply Reaches.step
  rw [stepi_at hc $k (by decide) (by cfacts) (by cfacts) (by cfacts) $d, $x:term]
  try simp (disch := simp) only [r_of_w_same, r_of_w_different, r_of_write_mem_bytes,
    BitVec.add_assoc, BitVec.reduceAdd, hI.pc]))

theorem ofNat_inj {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : BitVec.ofNat 64 i = BitVec.ofNat 64 j) : i = j := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact this

theorem add_ofNat_inj {a : BitVec 64} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j) : i = j :=
  ofNat_inj hi hj (by simpa using congrArg (fun x => x - a) h)

/-- The loop, by induction on the bytes left. -/
theorem loop (e : BitVec 64) (s₀ : ArmState) (dst src : BitVec 64) (len : Nat)
    (hc : WordsAt s₀ e CopyBytes.words) (hlen : len < 2 ^ 64)
    (hdisj : ∀ k j, k < len → j < len → dst + BitVec.ofNat 64 k ≠ src + BitVec.ofNat 64 j) :
    ∀ m S i, i + m = len → 0 < m → Inv e s₀ S dst src len i →
      Reaches S (fun s' => Copied s₀ s' dst src len) := by
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
  intro S i him _ hI
  have hx2 := hI.x2
  have hx1 := hI.x1
  have hx0 := hI.x0
  cstep 1 CopyBytes.dec_4 cb_4
  cstep 2 CopyBytes.dec_8 cb_8
  cstep 3 CopyBytes.dec_c cb_c
  cstep 4 CopyBytes.dec_10 cb_10
  cstep 5 CopyBytes.dec_14 cb_14
  simp only [hx2, hx1, hx0]
  -- the byte copied in this iteration
  have hsrc : read_mem (src + BitVec.ofNat 64 i) S = read_mem (src + BitVec.ofNat 64 i) s₀ :=
    hI.rest _ fun k hk e => hdisj k i (by omega) (by omega) e.symm
  have hm : len - i = m + 1 := by omega
  rw [hm]
  -- memory after the iteration
  have hmem : ∀ T : ArmState, (∀ a, read_mem a T =
      if a = dst + BitVec.ofNat 64 i then read_mem (src + BitVec.ofNat 64 i) s₀ else read_mem a S) →
      (∀ k, k < i + 1 → read_mem (dst + BitVec.ofNat 64 k) T = read_mem (src + BitVec.ofNat 64 k) s₀) ∧
      (∀ a, Outside a dst (i + 1) → read_mem a T = read_mem a s₀) := by
    intro T hT
    refine ⟨fun k hk => ?_, fun a ha => ?_⟩
    · rw [hT]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl]
      · rw [if_neg (fun e => hki (add_ofNat_inj (by omega) (by omega) e)), hI.copied k (by omega)]
    · rw [hT, if_neg (ha i (by omega))]
      exact hI.rest a fun k hk => ha k (by omega)
  have hT : ∀ (T : ArmState) (v : BitVec 8), v = setWidth 8 (setWidth 64 (read_mem_bytes 1 (src + BitVec.ofNat 64 i) S)) →
      (∀ a, read_mem a T = read_mem a (write_mem_bytes 1 (dst + BitVec.ofNat 64 i) v S)) →
      ∀ a, read_mem a T =
        if a = dst + BitVec.ofNat 64 i then read_mem (src + BitVec.ofNat 64 i) s₀ else read_mem a S := by
    intro T v hv hTU a
    rw [hTU, read_mem_wmb1, hv, byte_rt, hsrc]
  by_cases hm0 : m = 0
  · -- last byte: fall through to `ret`
    subst hm0
    simp only [show BitVec.ofNat 64 (0 + 1) = 1#64 from rfl, ↓reduceIte]
    cstep 6 CopyBytes.dec_18 cb_18
    apply Reaches.here
    refine ⟨by cfacts, ?_, fun k hk => ?_, fun a => by cfacts, ?_, ?_⟩
    · simp only [read_pc, read_gpr, BitVec.setWidth_eq]; cfacts; exact hI.gpr 30#5 (by decide)
    · have h0 : k ≠ 0#5 := by intro e; subst e; simp at hk
      have h1 : k ≠ 1#5 := by intro e; subst e; simp at hk
      have h2 : k ≠ 2#5 := by intro e; subst e; simp at hk
      have h8 : k ≠ 8#5 := by intro e; subst e; simp at hk
      simp only [read_gpr]
      simp (disch := simp [h0, h1, h2, h8]) only [r_of_w_different, r_of_write_mem_bytes]
      rw [hI.gpr k hk]
    · rw [show len = i + 1 by omega]
      refine (hmem _ (hT _ _ rfl fun a => by simp only [Trampoline.wmb_w, read_mem_of_w])).1
    · rw [show len = i + 1 by omega]
      refine (hmem _ (hT _ _ rfl fun a => by simp only [Trampoline.wmb_w, read_mem_of_w])).2
  · -- more bytes: back to the loop head
    have hne : ¬ BitVec.ofNat 64 (m + 1) = 1#64 := by
      intro e; apply hm0
      have := ofNat_inj (i := m + 1) (j := 1) (by omega) (by decide) e; omega
    simp only [hne, ↓reduceIte, show ¬ (0#1 : BitVec 1) = 1#1 by decide]
    refine ih _ (i + 1) (by omega) (by omega) ⟨by cfacts, ?_, ?_, ?_, ?_, fun k hk => ?_,
      fun a => by cfacts, ?_, ?_⟩
    · cfacts
    · cfacts; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    · cfacts; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    · cfacts
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · have h0 : k ≠ 0#5 := by intro e; subst e; simp at hk
      have h1 : k ≠ 1#5 := by intro e; subst e; simp at hk
      have h2 : k ≠ 2#5 := by intro e; subst e; simp at hk
      have h8 : k ≠ 8#5 := by intro e; subst e; simp at hk
      simp (disch := simp [h0, h1, h2, h8]) only [r_of_w_different, r_of_write_mem_bytes]
      exact hI.gpr k hk
    · refine (hmem _ (hT _ _ rfl fun a => by simp only [Trampoline.wmb_w, read_mem_of_w])).1
    · refine (hmem _ (hT _ _ rfl fun a => by simp only [Trampoline.wmb_w, read_mem_of_w])).2

/-- **E2: `copy_bytes`, compiled.** From an AAPCS64 entry state with `dst` in `x0` and the slice
    `src` (pointer `x1`, length `x2 = len`), where no byte of `[dst, dst + len)` is a byte of
    `[src, src + len)` (mod 2^64), the run reaches an AAPCS64 leaf return after which `dst + k`
    holds the entry's byte `src + k` for every `k < len`, and every byte outside
    `[dst, dst + len)` and the code are unchanged (`Copied`). -/
theorem copy_bytes_binary (e : BitVec 64) (s : ArmState) (dst src : BitVec 64) (len : Nat)
    (hc : WordsAt s e CopyBytes.words) (herr : read_err s = StateError.None) (hpc : read_pc s = e)
    (hx0 : read_gpr 64 0#5 s = dst) (hx1 : read_gpr 64 1#5 s = src)
    (hx2 : (read_gpr 64 2#5 s).toNat = len)
    (hdisj : ∀ k j, k < len → j < len → dst + BitVec.ofNat 64 k ≠ src + BitVec.ofNat 64 j) :
    Reaches s (fun s' => Copied s s' dst src len) := by
  simp only [read_gpr, BitVec.setWidth_eq] at hx0 hx1 hx2
  have hpc' : r StateField.PC s = e := hpc
  have herr' : r StateField.ERR s = StateError.None := herr
  have hlen : len < 2 ^ 64 := hx2 ▸ (r (StateField.GPR 2#5) s).isLt
  subst hpc'
  pstep 0 CopyBytes.dec_0 cb_0
  by_cases h0 : len = 0
  · -- empty: `cbz` to `ret`
    subst h0
    have : r (StateField.GPR 2#5) s = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx2)
    simp only [this, ↓reduceIte]
    pstep 6 CopyBytes.dec_18 cb_18
    apply Reaches.here
    refine ⟨by efacts, by simp only [read_pc, read_gpr, BitVec.setWidth_eq]; efacts, fun k hk => ?_,
      fun a => by efacts, fun k hk => absurd hk (by omega), fun a _ => by simp only [read_mem_of_w]⟩
    simp only [read_gpr]; simp (disch := simp) only [r_of_w_different]
  have hne : ¬ r (StateField.GPR 2#5) s = 0#64 := by
    intro h; apply h0; rw [← hx2, h]; rfl
  simp only [hne, ↓reduceIte]
  refine loop _ s dst src len hc hlen hdisj len _ 0 (by omega) (by omega)
    ⟨by efacts, by efacts, ?_, ?_, ?_, fun k hk => ?_, fun a => by efacts,
      fun k hk => absurd hk (by omega), fun a _ => by simp only [read_mem_of_w]⟩
  · efacts
  · efacts
  · efacts; rw [← hx2]; simp
  · simp (disch := simp) only [r_of_w_different]

end BinarySpike.ExecBuf
