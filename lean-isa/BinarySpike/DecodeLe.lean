import BinarySpike.Basic
import BinarySpike.Code.DecodeLe
import Generated.JamCodec.Funs
import Mathlib.Tactic.IntervalCases

/-!
# `jam_codec::decode_le`, compiled: the ARM64 code equals the Aeneas function

`decode_le(bs, pos, n)` folds `bs[pos + n - 1], …, bs[pos]` into a `u64`, most significant first,
with `x * 256 + byte`. Its compiled code (`Code/DecodeLe.lean`, 22 words) keeps a frame record
(`stp x29, x30`), runs a loop with three checks per byte (the `x * 256` overflow, the
`pos + i` overflow, the slice bound), and jumps to one of three panic blocks when a check fails:

| offset | block |
|---|---|
| `0x58` | `panic_const_mul_overflow` |
| `0x64` | `panic_const_add_overflow` |
| `0x70` | `panic_bounds_check` |

The main theorem `decode_le_binary` covers every input: whatever `bs`, `pos`, `n`, the run either
returns the Aeneas result or reaches a panic block exactly when the Aeneas function fails.
-/

namespace BinarySpike.DecodeLe

open BitVec Aeneas Aeneas.Std jam_codec

/-! ## Bit-level facts about the instructions' results -/

theorem lsr56 (v : BitVec 64) : (v.ror 56 &&& 18446744073709551615#64 &&& 255#64) = v >>> 56 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.ror, BitVec.getLsbD_rotateRight, hj]
  interval_cases j <;> simp

theorem lsl8 (v : BitVec 64) :
    (v.ror 56 &&& 18446744073709551360#64 &&& 18446744073709551615#64) = v <<< 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.ror, BitVec.getLsbD_rotateRight, hj]
  interval_cases j <;> simp


/-! ## The instructions' semantics, one lemma per word

Each is `simp` over LNSym's definitions (`state_simp_rules`); none uses `bv_decide`. -/

section sem
variable (s : ArmState)

local macro "sem" : tactic => `(tactic| simp [exec_inst, state_simp_rules, ldst_read, BitVec.lsb])

/-- `stp x29, x30, [sp, #-16]!` (needs a 16-byte aligned `sp`). -/
theorem ex_0 (ha : CheckSPAlignment s) : exec_inst i_0 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 31#5) (r (StateField.GPR 31#5) s + 18446744073709551600#64)
        (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 18446744073709551600#64)
          (r (StateField.GPR 30#5) s ++ r (StateField.GPR 29#5) s) s)) := by
  simp [i_0, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

/-- `mov x29, sp` -/
theorem ex_4 : exec_inst i_4 s =
    w (StateField.GPR 29#5) (r (StateField.GPR 31#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_4, exec_inst, state_simp_rules]

/-- `mov x8, xzr` -/
theorem ex_8 : exec_inst i_8 s =
    w (StateField.GPR 8#5) 0#64 (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_8, exec_inst, state_simp_rules]

/-- `cbz x3, 0x4c` -/
theorem ex_c : exec_inst i_c s =
    w StateField.PC (if r (StateField.GPR 3#5) s = 0#64 then r StateField.PC s + 64#64
      else r StateField.PC s + 4#64) s := by
  simp [i_c, exec_inst, state_simp_rules]

/-- `add x9, x3, x2` -/
theorem ex_10 : exec_inst i_10 s =
    w (StateField.GPR 9#5) (r (StateField.GPR 3#5) s + r (StateField.GPR 2#5) s)
      (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_10, exec_inst, state_simp_rules]

/-- `neg x10, x3` -/
theorem ex_14 : exec_inst i_14 s =
    w (StateField.GPR 10#5) (-r (StateField.GPR 3#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_14, exec_inst, state_simp_rules]

/-- `sub x9, x9, #1` -/
theorem ex_18 : exec_inst i_18 s =
    w (StateField.GPR 9#5) (r (StateField.GPR 9#5) s - 1#64) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_18, exec_inst, state_simp_rules]

/-- `lsr x11, x8, #56` -/
theorem ex_1c : exec_inst i_1c s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 11#5) (r (StateField.GPR 8#5) s >>> 56) s) := by
  simp [i_1c, exec_inst, state_simp_rules, lsr56]

/-- `cbnz x11, 0x58` -/
theorem ex_20 : exec_inst i_20 s =
    w StateField.PC (if r (StateField.GPR 11#5) s = 0#64 then r StateField.PC s + 4#64
      else r StateField.PC s + 56#64) s := by
  simp [i_20, exec_inst, state_simp_rules]

/-- The flags of `cmp x, y`. -/
def cmpFlags (x y : BitVec 64) (s : ArmState) : ArmState :=
  w (StateField.FLAG PFlag.V) (AddWithCarry x (~~~y) 1#1).snd.v
    (w (StateField.FLAG PFlag.C) (AddWithCarry x (~~~y) 1#1).snd.c
      (w (StateField.FLAG PFlag.Z) (AddWithCarry x (~~~y) 1#1).snd.z
        (w (StateField.FLAG PFlag.N) (AddWithCarry x (~~~y) 1#1).snd.n s)))

/-- `cmp x9, x2` -/
theorem ex_24 : exec_inst i_24 s =
    cmpFlags (r (StateField.GPR 9#5) s) (r (StateField.GPR 2#5) s)
      (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_24, exec_inst, state_simp_rules, cmpFlags]

/-- `b.lo 0x64` -/
theorem ex_28 : exec_inst i_28 s =
    if r (StateField.FLAG PFlag.C) s = 1#1 then w StateField.PC (r StateField.PC s + 4#64) s
    else w StateField.PC (r StateField.PC s + 60#64) s := by
  simp [i_28, exec_inst, state_simp_rules, BitVec.lsb]
  by_cases h : r (StateField.FLAG PFlag.C) s = 1#1 <;> simp [h]

/-- `cmp x9, x1` -/
theorem ex_2c : exec_inst i_2c s =
    cmpFlags (r (StateField.GPR 9#5) s) (r (StateField.GPR 1#5) s)
      (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_2c, exec_inst, state_simp_rules, cmpFlags]

/-- `b.hs 0x70` -/
theorem ex_30 : exec_inst i_30 s =
    if r (StateField.FLAG PFlag.C) s = 1#1 then w StateField.PC (r StateField.PC s + 64#64) s
    else w StateField.PC (r StateField.PC s + 4#64) s := by
  simp [i_30, exec_inst, state_simp_rules, BitVec.lsb]
  by_cases h : r (StateField.FLAG PFlag.C) s = 1#1 <;> simp [h]

/-- `lsl x8, x8, #8` -/
theorem ex_34 : exec_inst i_34 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 8#5) (r (StateField.GPR 8#5) s <<< 8) s) := by
  simp [i_34, exec_inst, state_simp_rules, lsl8]

/-- `ldrb w11, [x0, x9]` -/
theorem ex_38 : exec_inst i_38 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 11#5)
        (setWidth 64 (read_mem_bytes 1 (r (StateField.GPR 0#5) s + r (StateField.GPR 9#5) s) s)) s) := by
  simp [i_38, exec_inst, state_simp_rules, ldst_read, BitVec.lsb]

/-- `adds x10, x10, #1` -/
theorem ex_3c : exec_inst i_3c s =
    w (StateField.GPR 10#5) (r (StateField.GPR 10#5) s + 1#64)
      (w (StateField.FLAG PFlag.V) (AddWithCarry (r (StateField.GPR 10#5) s) 1#64 0#1).snd.v
        (w (StateField.FLAG PFlag.C) (AddWithCarry (r (StateField.GPR 10#5) s) 1#64 0#1).snd.c
          (w (StateField.FLAG PFlag.Z) (AddWithCarry (r (StateField.GPR 10#5) s) 1#64 0#1).snd.z
            (w (StateField.FLAG PFlag.N) (AddWithCarry (r (StateField.GPR 10#5) s) 1#64 0#1).snd.n
              (w StateField.PC (r StateField.PC s + 4#64) s))))) := by
  simp [i_3c, exec_inst, state_simp_rules]

/-- `sub x9, x9, #1` (second copy) -/
theorem ex_40 : exec_inst i_40 s =
    w (StateField.GPR 9#5) (r (StateField.GPR 9#5) s - 1#64) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_40, exec_inst, state_simp_rules]

/-- `orr x8, x8, x11` -/
theorem ex_44 : exec_inst i_44 s =
    w (StateField.GPR 8#5) (r (StateField.GPR 8#5) s ||| r (StateField.GPR 11#5) s)
      (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_44, exec_inst, state_simp_rules]

/-- `b.lo 0x1c` -/
theorem ex_48 : exec_inst i_48 s =
    if r (StateField.FLAG PFlag.C) s = 1#1 then w StateField.PC (r StateField.PC s + 4#64) s
    else w StateField.PC (r StateField.PC s + 18446744073709551572#64) s := by
  simp [i_48, exec_inst, state_simp_rules, BitVec.lsb]
  by_cases h : r (StateField.FLAG PFlag.C) s = 1#1 <;> simp [h]

/-- `mov x0, x8` -/
theorem ex_4c : exec_inst i_4c s =
    w (StateField.GPR 0#5) (r (StateField.GPR 8#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_4c, exec_inst, state_simp_rules]

/-- `ldp x29, x30, [sp], #16` (needs a 16-byte aligned `sp`). -/
theorem ex_50 (ha : CheckSPAlignment s) : exec_inst i_50 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 31#5) (r (StateField.GPR 31#5) s + 16#64)
        (w (StateField.GPR 30#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s) s))
          (w (StateField.GPR 29#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s) s)) s))) := by
  simp [i_50, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

/-- `ret` -/
theorem ex_54 : exec_inst i_54 s = w StateField.PC (r (StateField.GPR 30#5) s) s := by
  simp [i_54, exec_inst, state_simp_rules]

end sem

/-! ## Memory: the frame record -/

theorem read_mem_bytes_congr {s s' : ArmState} (h : ∀ a, read_mem a s = read_mem a s') (n : Nat)
    (a : BitVec 64) : read_mem_bytes n a s = read_mem_bytes n a s' := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [read_mem_bytes, h, ih]

/-- `n` bytes read back as the number whose base-256 digits they are. -/
theorem read_mem_bytes_toNat_of_bytes (s : ArmState) (n : Nat) (a : BitVec 64) (V : Nat)
    (h : ∀ k, k < n → (read_mem (a + BitVec.ofNat 64 k) s).toNat = V / 256 ^ k % 256) :
    (read_mem_bytes n a s).toNat = V % 256 ^ n := by
  induction n generalizing a V with
  | zero => simp [read_mem_bytes, Nat.mod_one]
  | succ n ih =>
    rw [PVMLemmas.read_mem_bytes_succ, ih (a + 1#64) (V / 256)]
    · have h0 := h 0 (by omega)
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, pow_zero, Nat.div_one] at h0
      rw [h0, pow_succ, mul_comm (256 ^ n) 256, Nat.mod_mul]
    · intro k hk
      have := h (k + 1) (by omega)
      rw [show a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega, this,
        Nat.div_div_eq_div_mul, pow_succ, mul_comm (256 ^ k) 256]

/-- Reading back the 16 bytes just written. -/
theorem read_mem_bytes_write_mem_bytes_16 (s : ArmState) (a : BitVec 64) (v : BitVec 128) :
    read_mem_bytes 16 a (write_mem_bytes 16 a v s) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read_mem_bytes_toNat_of_bytes _ 16 a v.toNat]
  · rw [Nat.mod_eq_of_lt]; have := v.isLt; simpa using this
  · intro k hk
    rw [PVMLemmas.read_mem_write_mem_bytes_eq 16 k a v s hk (by decide)]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl

/-! ## The frame invariant and the exit path -/

/-- The panic blocks' offsets. -/
def panics : List Nat := [0x58, 0x64, 0x70]

/-- Memory after the prologue's `stp x29, x30, [sp, #-16]!`. -/
def frameMem (s₀ : ArmState) : ArmState :=
  write_mem_bytes 16 (sp s₀ - 16#64) (read_gpr 64 30#5 s₀ ++ read_gpr 64 29#5 s₀) s₀

/-- What holds from the end of the prologue to the epilogue: no error, the code and the
    callee-saved registers `X19`–`X28` untouched, memory as after the prologue, `sp` and `x29` at
    the frame record, `x30` still the return address. -/
structure FI (s₀ s : ArmState) : Prop where
  err : r StateField.ERR s = StateError.None
  code : ∀ a, fetch_inst a s = fetch_inst a s₀
  mem : ∀ a, read_mem a s = read_mem a (frameMem s₀)
  spv : r (StateField.GPR 31#5) s = sp s₀ - 16#64
  x29 : r (StateField.GPR 29#5) s = sp s₀ - 16#64
  x30 : r (StateField.GPR 30#5) s = r (StateField.GPR 30#5) s₀
  callee : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 28 →
    r (StateField.GPR k) s = r (StateField.GPR k) s₀

/-- Reads of `w` at another field, of the error field, and of code; for discharging step side
    conditions. -/
macro "sfacts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    fetch_inst_of_write_mem_bytes, r_of_write_mem_bytes, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceMul, Nat.reduceMul, BitVec.ofNat_eq_ofNat] <;> (try assumption) <;> (try rfl)))

theorem aligned_of {v : BitVec 64} (h : v.toNat % 16 = 0) : Aligned v 4 := by
  simp only [Aligned]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]
  omega

/-- FI is kept by writes to registers other than `X19`–`X31` and to the pc and flags. -/
theorem FI.w {s₀ s : ArmState} (h : FI s₀ s) (fld : StateField) (v : state_value fld)
    (hfld : ∀ k : BitVec 5, fld = StateField.GPR k → k.toNat < 19)
    (herr : fld ≠ StateField.ERR) : FI s₀ (w fld v s) := by
  have hne : ∀ k : BitVec 5, 19 ≤ k.toNat → StateField.GPR k ≠ fld := by
    intro k hk e; have := hfld k e.symm; omega
  refine ⟨?_, fun a => by rw [fetch_inst_of_w]; exact h.code a,
    fun a => by rw [read_mem_of_w]; exact h.mem a, ?_, ?_, ?_, fun k hk hk' => ?_⟩
  · rw [r_of_w_different (Ne.symm herr)]; exact h.err
  · rw [r_of_w_different (hne 31#5 (by decide))]; exact h.spv
  · rw [r_of_w_different (hne 29#5 (by decide))]; exact h.x29
  · rw [r_of_w_different (hne 30#5 (by decide))]; exact h.x30
  · rw [r_of_w_different (hne k hk)]; exact h.callee k hk hk'

theorem ext_hi (a b : BitVec 64) : extractLsb' 64 64 (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hj]

theorem ext_lo (a b : BitVec 64) : extractLsb' 0 64 (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hj]

theorem FI.frame {s₀ s : ArmState} (h : FI s₀ s) :
    read_mem_bytes 16 (sp s₀ - 16#64) s = read_gpr 64 30#5 s₀ ++ read_gpr 64 29#5 s₀ := by
  rw [read_mem_bytes_congr h.mem]; exact read_mem_bytes_write_mem_bytes_16 _ _ _

theorem FI.mem_out {s₀ s : ArmState} (h : FI s₀ s) (a : BitVec 64)
    (ha : 16 ≤ (a - (sp s₀ - BitVec.ofNat 64 16)).toNat) : read_mem a s = read_mem a s₀ := by
  rw [h.mem]; exact PVMLemmas.read_mem_write_mem_bytes_ne 16 a _ _ s₀ ha

/-- **Exit path.** From `0x4c` with FI, `mov x0, x8 ; ldp x29, x30, [sp], #16 ; ret` returns
    `x8`. -/
theorem exit_ok (e : BitVec 64) (s₀ s : ArmState) (hc : WordsAt s₀ e words)
    (hal : (sp s₀).toNat % 16 = 0) (h : FI s₀ s)
    (hpc : r StateField.PC s = e + 76#64) :
    Reaches s (fun s' => Returns s₀ s' 16 ∧ read_gpr 64 0#5 s' = r (StateField.GPR 8#5) s) := by
  have herr := h.err
  -- 0x4c: mov x0, x8
  apply Reaches.step
  rw [stepi_at hc 19 (by decide) (h.code _) herr (by show r StateField.PC s = _; rw [hpc]) dec_4c, ex_4c]
  -- 0x50: ldp x29, x30, [sp], #16
  apply Reaches.step
  have hal' : (sp s₀ - 16#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub]; simp; omega
  rw [stepi_at hc 20 (by decide) (by sfacts <;> exact h.code _) (by sfacts) (by sfacts <;> (rw [hpc]; sfacts))
    dec_50, ex_50 _ (by
      show Aligned (read_gpr 64 31#5 _) 4
      simp (disch := simp) only [read_gpr, r_of_w_different, BitVec.setWidth_eq, h.spv]
      exact aligned_of hal')]
  -- 0x54: ret
  apply Reaches.step
  rw [stepi_at hc 21 (by decide) (by sfacts <;> exact h.code _) (by sfacts)
    (by sfacts <;> (rw [hpc]; sfacts)) dec_54, ex_54]
  apply Reaches.here
  have hf := h.frame
  have hf' : read_mem_bytes 16 (r (StateField.GPR 31#5) s₀ - 16#64) s =
      r (StateField.GPR 30#5) s₀ ++ r (StateField.GPR 29#5) s₀ := by simpa [read_gpr] using hf
  refine ⟨⟨?_, ?_, ?_, fun k hk hk' => ?_, fun a => ?_, fun a ha => ?_⟩, ?_⟩
  · sfacts
  · sfacts
    rw [read_mem_bytes_of_w, read_mem_bytes_of_w, h.spv, hf, ext_hi]
  · simp (disch := simp) only [sp, read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq, h.spv]
    simp
  · by_cases e29 : k = 29#5
    · subst e29
      simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq, h.spv,
        read_mem_bytes_of_w, hf', ext_lo]
    · have hk30 : k ≠ 30#5 := by intro e; subst e; simp at hk'
      have hk31 : k ≠ 31#5 := by intro e; subst e; simp at hk'
      have hk0 : k ≠ 0#5 := by intro e; subst e; simp at hk
      simp only [read_gpr, BitVec.setWidth_eq]
      simp (disch := simp [hk31, hk30, e29, hk0]) only [r_of_w_different]
      exact h.callee k hk (by
        rcases Nat.lt_or_ge k.toNat 29 with h1 | h1
        · omega
        · exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) e29)
  · simp only [fetch_inst_of_w]; exact h.code a
  · simp only [read_mem_of_w]; exact h.mem_out a ha
  · simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]

/-! ## Aeneas's checked arithmetic, as cases -/

theorem tryMk_ok {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ z, UScalar.tryMk ty n = .ok z ∧ z.val = n := by
  have := UScalar.tryMkOpt_eq ty n
  cases hh : UScalar.tryMkOpt ty n with
  | none => simp [hh, UScalar.inBounds] at this; omega
  | some z => exact ⟨z, by simp [UScalar.tryMk, Result.ofOption, hh], by simp [hh] at this; exact this.1⟩

theorem tryMk_fail {ty : UScalarTy} {n : Nat} (h : 2 ^ ty.numBits ≤ n) :
    ∃ e, UScalar.tryMk ty n = .fail e := by
  have := UScalar.tryMkOpt_eq ty n
  cases hh : UScalar.tryMkOpt ty n with
  | none => exact ⟨.integerOverflow, by simp [UScalar.tryMk, Result.ofOption, hh]⟩
  | some z => simp [hh, UScalar.inBounds] at this; omega

theorem index_ok (bs : Slice U8) (i : Usize) (h : i.val < bs.length) :
    Slice.index_usize bs i = .ok bs.val[i.val] := by
  simp [Slice.index_usize, h]

theorem index_fail (bs : Slice U8) (i : Usize) (h : bs.length ≤ i.val) :
    Slice.index_usize bs i = .fail .arrayOutOfBounds := by
  have : (bs.val)[i.val]? = none := List.getElem?_eq_none (by simpa [Slice.length] using h)
  simp [Slice.index_usize, this]

theorem usize_pow_le : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

/-! ## Flags -/

theorem adds1_c (v : BitVec 64) :
    (AddWithCarry v 1#64 0#1).snd.c = if v.toNat = 2 ^ 64 - 1 then 1#1 else 0#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth]
  have hv := v.isLt
  by_cases h : v.toNat = 2 ^ 64 - 1
  · rw [if_pos h, if_neg]
    intro e; have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add] at this; omega
  · rw [if_neg h, if_pos]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_add]; omega

theorem cmp_c_toNat (x y : BitVec 64) :
    (AddWithCarry x (~~~y) 1#1).snd.c = if x.toNat < y.toNat then 0#1 else 1#1 := by
  rw [PVMLemmas.cmp_c]; simp [BitVec.ult]

/-! ## Values -/

theorem rmb1 (a : BitVec 64) (s : ArmState) : (read_mem_bytes 1 a s : BitVec 8) = read_mem a s := by
  apply BitVec.eq_of_toNat_eq; exact PVMLemmas.read_mem_bytes_one a s

theorem orr_byte (x : BitVec 64) (b : BitVec 8) (hx : x.toNat < 2 ^ 56) :
    ((x <<< 8) ||| setWidth 64 b).toNat = x.toNat * 256 + b.toNat := by
  rw [← BitVec.add_eq_or_of_and_eq_zero]
  · have := b.isLt
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero]
    by_cases h8 : j < 8
    · simp [h8]
    · simp [h8, BitVec.getLsbD_of_ge b j (by omega)]

theorem x9_toNat (r2 : BitVec 64) (i : Nat) (hi : i + 1 < 2 ^ 64) :
    (r2 + BitVec.ofNat 64 (i + 1) - 1#64).toNat = (r2.toNat + i) % 2 ^ 64 := by
  have := r2.isLt
  simp [BitVec.toNat_sub, BitVec.toNat_add, Nat.mod_eq_of_lt hi]; omega

theorem x9_eq (r2 : BitVec 64) (i : Nat) :
    r2 + BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 (r2.toNat + i) := by
  apply BitVec.eq_of_toNat_eq
  have := r2.isLt
  simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

theorem x10_toNat (i : Nat) (hi : i + 1 < 2 ^ 64) :
    (-BitVec.ofNat 64 (i + 1)).toNat = 2 ^ 64 - 1 ↔ i = 0 := by
  simp [BitVec.toNat_neg, Nat.mod_eq_of_lt hi]; omega

theorem usize_lt (u : Usize) : u.val < 2 ^ 64 := lt_of_lt_of_le u.hBounds usize_pow_le

theorem slice_len_lt (bs : Slice U8) : bs.length < 2 ^ UScalarTy.Usize.numBits := by
  have := bs.property
  rcases System.Platform.numBits_eq with h | h <;>
    simp_all [Usize.max_def, Usize.numBits, UScalarTy.numBits, Slice.length] <;> omega

set_option hygiene false in
/-- One step at word `k`: the instruction (decode lemma `d`, semantics `x`), then normalise the
    state. Uses the local hypotheses `hc` (code) and `hcode` (code unchanged). -/
macro "xstep " k:num d:ident x:ident : tactic => `(tactic| (
  apply Reaches.step
  rw [stepi_at hc $k (by decide) (by sfacts <;> exact hcode _) (by sfacts) (by sfacts) $d, $x:term]
  simp (disch := simp) only [cmpFlags, r_of_w_same, r_of_w_different, BitVec.add_assoc,
    BitVec.reduceAdd, w_of_w_shadow, read_mem_bytes_of_w, read_mem_of_w]))

/-- FI through a chain of register, pc and flag writes (none to `X19`–`X31`). -/
macro "fi_chain " h:term : tactic => `(tactic| (
  repeat (first
    | exact $h
    | refine FI.w ?_ _ _ (by intro k hk; cases hk <;> decide) (by simp))))

theorem loop_zero (bs : Slice U8) (pos : Usize) (x : U64) (i : Usize) (hi : i.val = 0) :
    decode_le_loop bs pos x i = Result.ok x := by
  rw [decode_le_loop]
  have : ¬ i > 0#usize := by show ¬ (0#usize).val < i.val; simp [hi]
  simp only [this, if_false]

/-! ## The loop -/

/-- How the result sits in registers: `X0` holds the `u64`. -/
def res (s : ArmState) (v : U64) : Prop := read_gpr 64 0#5 s = v.bv

/-- Byte `j` of the slice at `p` lies outside the 16-byte frame record below `sp₀`. -/
def OutsideFrame (s₀ : ArmState) (a : BitVec 64) : Prop :=
  16 ≤ (a - (sp s₀ - 16#64)).toNat

/-- The loop head `0x1c`, with Aeneas loop state `x` and `i ≥ 1` bytes left: `x8 = x`,
    `x9 = pos + i - 1`, `x10 = -i`, the arguments `x0`–`x2` as at entry. -/
structure Inv (e : BitVec 64) (s₀ s : ArmState) (x : U64) (i : Nat) : Prop where
  fi : FI s₀ s
  pc : r StateField.PC s = e + 28#64
  x0 : r (StateField.GPR 0#5) s = r (StateField.GPR 0#5) s₀
  x1 : r (StateField.GPR 1#5) s = r (StateField.GPR 1#5) s₀
  x2 : r (StateField.GPR 2#5) s = r (StateField.GPR 2#5) s₀
  x8 : r (StateField.GPR 8#5) s = x.bv
  x9 : r (StateField.GPR 9#5) s = r (StateField.GPR 2#5) s₀ + BitVec.ofNat 64 i - 1#64
  x10 : r (StateField.GPR 10#5) s = -BitVec.ofNat 64 i

section loop

variable (e : BitVec 64) (s₀ : ArmState) (bs : Slice U8) (pos : Usize)
  (hc : WordsAt s₀ e words) (hal : (sp s₀).toNat % 16 = 0)
  (hlen : (r (StateField.GPR 1#5) s₀).toNat = bs.length)
  (hpos : (r (StateField.GPR 2#5) s₀).toNat = pos.val)
  (hmem : ∀ j (h : j < bs.length),
    read_mem (r (StateField.GPR 0#5) s₀ + BitVec.ofNat 64 j) s₀ = (bs.val[j]'h).bv)
  (hdisj : ∀ j, j < bs.length → OutsideFrame s₀ (r (StateField.GPR 0#5) s₀ + BitVec.ofNat 64 j))
include hc hal hlen hpos hmem hdisj

theorem loop (i : Nat) (hi : 1 ≤ i) (x : U64) (iu : Usize) (s : ArmState) (hiu : iu.val = i)
    (h : Inv e s₀ s x i) :
    Reaches s (Outcome s₀ 16 e panics res (decode_le_loop bs pos x iu)) := by
  induction i generalizing x iu s with
  | zero => omega
  | succ i ih =>
  have herr := h.fi.err
  have hcode := h.fi.code
  -- Aeneas: the first two lines of the body
  rw [decode_le_loop]
  have hgt : iu > 0#usize := by
    show (0#usize).val < iu.val; simp; omega
  simp only [hgt, if_true]
  obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, iu - 1#usize = Result.ok i1 ∧ i1.val = i := by
    refine ⟨⟨BitVec.ofNat _ (iu.val - 1)⟩, ?_, ?_⟩
    · show UScalar.sub _ _ = _
      simp only [UScalar.sub]; rw [if_neg (by simp; omega)]; simp
    · show (BitVec.ofNat _ (iu.val - 1)).toNat = i
      have := iu.hBounds
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [hi1, bind_tc_ok, bind_ok, bind_tc_eq]
  -- 0x1c: lsr x11, x8, #56
  apply Reaches.step
  rw [stepi_at hc 7 (by decide) (hcode _) herr (by show r StateField.PC s = _; rw [h.pc])
    dec_1c, ex_1c]
  -- 0x20: cbnz x11, 0x58
  apply Reaches.step
  rw [stepi_at hc 8 (by decide) (by sfacts <;> exact hcode _) (by sfacts)
    (by sfacts <;> (rw [h.pc]; sfacts)) dec_20, ex_20]
  simp (disch := simp) only [r_of_w_same, r_of_w_different, h.x8, h.pc, BitVec.add_assoc,
    BitVec.reduceAdd]
  have hmul : x * 256#u64 = UScalar.tryMk .U64 (x.val * 256) := rfl
  by_cases hx : x.val < 2 ^ 56
  · have h11 : x.bv >>> 56 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    obtain ⟨i2, hi2, hi2v⟩ := tryMk_ok (ty := .U64) (n := x.val * 256)
      (by simp [UScalarTy.numBits]; omega)
    rw [hmul, hi2, bind_ok]
    simp only [h11, if_true]
    have hiu' : i + 1 < 2 ^ 64 := hiu ▸ usize_lt iu
    have hP : (r (StateField.GPR 2#5) s₀).toNat = pos.val := hpos
    -- 0x24: cmp x9, x2 ; 0x28: b.lo 0x64
    xstep 9 dec_24 ex_24
    xstep 10 dec_28 ex_28
    simp only [cmp_c_toNat, h.x9, h.x2, x9_toNat _ _ hiu']
    have hadd : pos + i1 = UScalar.tryMk .Usize (pos.val + i1.val) := rfl
    by_cases hA : 2 ^ 64 ≤ pos.val + i
    · -- the `pos + i` overflow: both panic
      obtain ⟨err, herr2⟩ := tryMk_fail (ty := .Usize) (n := pos.val + i1.val)
        (by have := usize_pow_le; omega)
      rw [hadd, herr2, bind_fail]
      have := usize_lt pos
      have hlt : ((r (StateField.GPR 2#5) s₀).toNat + i) % 2 ^ 64 < (r (StateField.GPR 2#5) s₀).toNat := by
        rw [hP, Nat.mod_eq_sub_mod hA, Nat.mod_eq_of_lt (by omega)]; omega
      rw [if_pos hlt, if_neg (by decide)]
      apply Reaches.here
      refine Or.inr ⟨err, rfl, by sfacts, 0x64, by simp [panics], by sfacts⟩
    have hnA : (r (StateField.GPR 2#5) s₀).toNat + i < 2 ^ 64 := by rw [hP]; omega
    rw [Nat.mod_eq_of_lt hnA]
    simp only [show ¬ ((r (StateField.GPR 2#5) s₀).toNat + i < (r (StateField.GPR 2#5) s₀).toNat)
      by omega, if_false, if_true]
    -- 0x2c: cmp x9, x1 ; 0x30: b.hs 0x70
    xstep 11 dec_2c ex_2c
    xstep 12 dec_30 ex_30
    have hnA' : pos.val + i < 2 ^ 64 := by omega
    simp only [cmp_c_toNat, h.x9, h.x1, x9_toNat _ _ hiu', Nat.mod_eq_of_lt hnA, hlen, hP,
      Nat.mod_eq_of_lt hnA']
    by_cases hB : bs.length ≤ pos.val + i
    · -- out of bounds (or, on a 32-bit `usize`, the `pos + i` overflow): both panic
      obtain ⟨err, herr2⟩ : ∃ err, (do
          let i3 ← pos + i1
          let i4 ← bs.index_usize i3
          let i5 ← lift (UScalar.cast UScalarTy.U64 i4)
          let x1 ← i2 + i5
          decode_le_loop bs pos x1 i1) = Result.fail err := by
        rw [hadd]
        by_cases hN : pos.val + i1.val < 2 ^ UScalarTy.Usize.numBits
        · obtain ⟨i3, hi3, hi3v⟩ := tryMk_ok hN
          rw [hi3, bind_ok, index_fail bs i3 (by omega), bind_fail]; exact ⟨_, rfl⟩
        · obtain ⟨err, herr2⟩ := tryMk_fail (ty := .Usize) (Nat.le_of_not_lt hN)
          rw [herr2, bind_fail]; exact ⟨_, rfl⟩
      rw [herr2]
      simp only [show ¬ (pos.val + i < bs.length) by omega, if_false, if_true]
      apply Reaches.here
      refine Or.inr ⟨err, rfl, by sfacts, 0x70, by simp [panics], by sfacts⟩
    simp only [show pos.val + i < bs.length by omega, if_true,
      show ¬ (0#1 : BitVec 1) = 1#1 by decide, if_false]
    have hlt := slice_len_lt bs
    obtain ⟨i3, hi3, hi3v⟩ := tryMk_ok (ty := .Usize) (n := pos.val + i1.val) (by omega)
    rw [hadd, hi3, bind_ok, index_ok bs i3 (by omega), bind_ok]
    have hj : pos.val + i < bs.length := by omega
    have hbyte : (read_mem_bytes 1 (r (StateField.GPR 0#5) s₀ + BitVec.ofNat 64 (pos.val + i)) s
        : BitVec 8) = (bs.val[pos.val + i]'hj).bv := by
      rw [rmb1, h.fi.mem, frameMem, PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (hdisj _ hj),
        hmem _ hj]
    -- 0x34 lsl ; 0x38 ldrb ; 0x3c adds ; 0x40 sub ; 0x44 orr ; 0x48 b.lo
    xstep 13 dec_34 ex_34
    xstep 14 dec_38 ex_38
    xstep 15 dec_3c ex_3c
    xstep 16 dec_40 ex_40
    xstep 17 dec_44 ex_44
    xstep 18 dec_48 ex_48
    simp only [h.x0, h.x8, h.x9, h.x10, x9_eq, hP, hbyte, adds1_c, x10_toNat i hiu']
    -- Aeneas: the cast and `x * 256 + byte`
    have hi3lt : i3.val < bs.val.length := by
      have : bs.length = bs.val.length := rfl; omega
    have hb : (bs.val[pos.val + i]'hj).val < 256 := by
      have := (bs.val[pos.val + i]'hj).hBounds; simpa [UScalarTy.numBits] using this
    have hcast : (UScalar.cast .U64 (bs.val[i3.val]'hi3lt)).val = (bs.val[pos.val + i]'hj).val := by
      simp only [UScalar.cast_val_eq, hi3v, hi1v]
      simp only [UScalarTy.numBits]; omega
    obtain ⟨x1, hx1, hx1v⟩ := tryMk_ok (ty := .U64)
      (n := i2.val + (UScalar.cast .U64 (bs.val[i3.val]'hi3lt)).val)
      (by rw [hcast, hi2v]; simp only [UScalarTy.numBits]; omega)
    rw [lift, bind_ok, show i2 + UScalar.cast .U64 (bs.val[i3.val]'hi3lt) = UScalar.tryMk .U64
      (i2.val + (UScalar.cast .U64 (bs.val[i3.val]'hi3lt)).val) from rfl, hx1, bind_ok]
    have hX8 : x.bv <<< 8 ||| setWidth 64 (bs.val[pos.val + i]'hj).bv = x1.bv := by
      apply BitVec.eq_of_toNat_eq
      rw [orr_byte _ _ (by simpa using hx)]
      simp only [UScalar.bv_toNat, hx1v, hi2v, hcast]
    rw [hX8]
    rcases Nat.eq_zero_or_pos i with h0 | hpos'
    · -- last byte: fall through to the epilogue
      subst h0
      simp only [if_true]
      rw [loop_zero bs pos x1 i1 hi1v]
      refine (exit_ok e s₀ _ hc hal (by fi_chain h.fi) (by sfacts)).mono ?_
      rintro s' ⟨hr, hx0⟩
      refine Or.inl ⟨x1, rfl, hr, ?_⟩
      rw [res, hx0]; sfacts
    · -- more bytes: back to the loop head
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp only [show ¬ (k + 1 = 0) by omega, if_false, show ¬ (0#1 : BitVec 1) = 1#1 by decide]
      refine ih (by omega) x1 i1 _ hi1v ⟨by fi_chain h.fi, by sfacts, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · sfacts; exact h.x0
      · sfacts; exact h.x1
      · sfacts; exact h.x2
      · sfacts
      · sfacts; apply BitVec.eq_of_toNat_eq; have := usize_lt pos
        simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
      · sfacts; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg, BitVec.toNat_add]; omega
  · have h11 : ¬ x.bv >>> 56 = 0#64 := by
      intro e; have := congrArg BitVec.toNat e
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this; omega
    obtain ⟨err, herr2⟩ := tryMk_fail (ty := .U64) (n := x.val * 256)
      (by simp [UScalarTy.numBits]; omega)
    rw [hmul, herr2, bind_fail]
    simp only [h11, if_false]
    apply Reaches.here
    refine Or.inr ⟨err, rfl, by sfacts, 0x58, by simp [panics], by sfacts⟩

end loop

/-! ## The whole function -/

theorem sub16 (v : BitVec 64) : v + 18446744073709551600#64 = v - 16#64 := by
  rw [BitVec.sub_eq_add_neg]; congr 1

/-- **`decode_le`, compiled.** Let `s` be an AAPCS64 entry state for
    `decode_le(bs, pos, n)`: the pc at the function's code (`words`, at `e`), `sp` 16-byte
    aligned, the slice pointer in `x0` with its length in `x1`, `pos` in `x2`, `n` in `x3`, the
    slice's bytes in memory at the pointer and outside the 16 bytes below `sp`. Then LNSym's run
    from `s` reaches either an AAPCS64 return with `x0 = v`, when the Aeneas function returns
    `ok v`, or a panic block, when it fails. -/
theorem decode_le_binary (e : BitVec 64) (s : ArmState) (bs : Slice U8) (pos n : Usize)
    (hc : WordsAt s e words) (herr : read_err s = StateError.None) (hpc : read_pc s = e)
    (hal : (sp s).toNat % 16 = 0)
    (hlen : (read_gpr 64 1#5 s).toNat = bs.length)
    (hpos : (read_gpr 64 2#5 s).toNat = pos.val)
    (hn : (read_gpr 64 3#5 s).toNat = n.val)
    (hmem : ∀ j (h : j < bs.length), read_mem (read_gpr 64 0#5 s + BitVec.ofNat 64 j) s = (bs.val[j]'h).bv)
    (hdisj : ∀ j, j < bs.length → OutsideFrame s (read_gpr 64 0#5 s + BitVec.ofNat 64 j)) :
    Reaches s (Outcome s 16 e panics res (decode_le bs pos n)) := by
  simp only [read_gpr, BitVec.setWidth_eq] at hlen hpos hn hmem hdisj
  have hcode : ∀ a, fetch_inst a s = fetch_inst a s := fun _ => rfl
  rw [decode_le]
  -- 0x0: stp x29, x30, [sp, #-16]!
  apply Reaches.step
  rw [stepi_at hc 0 (by decide) rfl herr (by simpa using hpc) dec_0, ex_0 _ (aligned_of hal)]
  have hpc' : r StateField.PC s = e := hpc
  simp only [sub16, hpc']
  -- 0x4: mov x29, sp ; 0x8: mov x8, xzr ; 0xc: cbz x3, 0x4c
  xstep 1 dec_4 ex_4
  xstep 2 dec_8 ex_8
  xstep 3 dec_c ex_c
  simp only [r_of_write_mem_bytes]
  have hsp' : sp s = r (StateField.GPR 31#5) s := by simp [sp, read_gpr]
  have hFI1 : FI s (w (StateField.GPR 29#5) (r (StateField.GPR 31#5) s - 16#64)
      (w StateField.PC (e + 8#64) (w (StateField.GPR 31#5) (r (StateField.GPR 31#5) s - 16#64)
        (write_mem_bytes 16 (r (StateField.GPR 31#5) s - 16#64)
          (r (StateField.GPR 30#5) s ++ r (StateField.GPR 29#5) s) s)))) := by
    refine ⟨by sfacts, fun a => by sfacts, fun a => ?_, by sfacts, by sfacts,
      by sfacts, fun k hk hk' => ?_⟩
    · simp only [read_mem_of_w, frameMem, read_gpr, BitVec.setWidth_eq, hsp']
    · have h29 : k ≠ 29#5 := by intro e; subst e; simp at hk'
      have h31 : k ≠ 31#5 := by intro e; subst e; simp at hk'
      simp (disch := simp [h29, h31]) only [r_of_w_different, r_of_write_mem_bytes]
  by_cases hz : r (StateField.GPR 3#5) s = 0#64
  · -- n = 0: straight to the epilogue
    have hn0 : n.val = 0 := by rw [← hn, hz]; rfl
    simp only [hz, if_true]
    rw [loop_zero bs pos _ n hn0]
    refine (exit_ok e s _ hc hal (by fi_chain hFI1) (by sfacts)).mono ?_
    rintro s' ⟨hr, hx0⟩
    refine Or.inl ⟨0#u64, rfl, hr, ?_⟩
    rw [res, hx0]; sfacts
  · have hn1 : 1 ≤ n.val := by
      rw [← hn]; rcases Nat.eq_zero_or_pos (r (StateField.GPR 3#5) s).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
      · exact h0
    simp only [hz, if_false]
    -- 0x10: add x9, x3, x2 ; 0x14: neg x10, x3 ; 0x18: sub x9, x9, #1
    xstep 4 dec_10 ex_10
    xstep 5 dec_14 ex_14
    xstep 6 dec_18 ex_18
    have hx3 : r (StateField.GPR 3#5) s = BitVec.ofNat 64 n.val := by
      apply BitVec.eq_of_toNat_eq; rw [hn]; simp; exact (Nat.mod_eq_of_lt (usize_lt n)).symm
    refine loop e s bs pos hc hal hlen hpos hmem hdisj n.val hn1 0#u64 n _ rfl
      ⟨by fi_chain hFI1, by sfacts, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · sfacts
    · sfacts
    · sfacts
    · sfacts
    · sfacts; rw [hx3, BitVec.add_comm]
    · sfacts; rw [hx3]

end BinarySpike.DecodeLe
