import BinarySpike.Basic
import BinarySpike.Code.LeadingOnes
import Generated.JamCodec.Funs
import PVMLemmas.TestCompare

/-!
# `jam_codec::leading_ones`, compiled: the ARM64 code equals the Aeneas function

LLVM unrolls the loop `while l < 8 && (b >> (7 - l)) & 1 == 1 { l += 1 }` into a ladder of
`tbnz` tests (`Code/LeadingOnes.lean`, 26 words, a leaf):

```
 0: tbnz w0, #7, 0xc ;  4: mov x0, xzr ; 8: ret          -- bit 7 clear: 0
 c: and  w8, w0, #0xff
10: tbnz w8, #6, 0x1c ; 14: mov w0, #1 ; 18: ret          -- bit 6 clear: 1
 …  (bits 5 … 1, results 2 … 6)
58: tst w8, #1 ; 5c: mov w8, #7 ; 60: cinc x0, x8, ne ; 64: ret   -- 7 or 8
```

The argument is a `u8`: AAPCS64 leaves bits 8–63 of `x0` unspecified, so the theorem only assumes
the low byte. The result is a `usize`, compared through `toNat`. The proof uses LNSym's TBZ/TBNZ
semantics added in the fork (`lnsym-patch/`).
-/

namespace BinarySpike.LeadingOnes

open BitVec Aeneas Aeneas.Std jam_codec

/-! ## The Aeneas side: one rung of the loop at a time -/

theorem bit_test (b : U8) (k : Nat) (hk : k < 8) :
    ((b.bv >>> k) &&& 1#8 = 1#8) ↔ b.bv.getLsbD k = true := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 8 => v.getLsbD 0) h
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hk] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    by_cases j0 : j = 0
    · subst j0; simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h]
    · simp [BitVec.getLsbD_and, j0]

/-- The rung for `l = n < 8`: with bit `7 - n` set, go on to `l + 1`; with it clear, stop at `l`. -/
theorem loop_rung (b : U8) (l : Usize) (n : Nat) (hl : l.val = n) (hn : n < 8) :
    leading_ones_loop b l =
      if b.bv.getLsbD (7 - n) = true then
        (do let l1 ← l + 1#usize; leading_ones_loop b l1)
      else Result.ok l := by
  rw [leading_ones_loop]
  have hlt : l < 8#usize := by show l.val < (8#usize).val; simp [hl]; omega
  rw [if_pos hlt]
  have hsub : 7#usize - l = Result.ok ⟨BitVec.ofNat _ (7 - n)⟩ := by
    show UScalar.sub _ _ = _
    simp only [UScalar.sub]; rw [if_neg (by simp [hl]; omega)]; simp [hl]
  simp only [hsub, bind_tc_eq, bind_ok]
  have hsh : (b >>> (⟨BitVec.ofNat _ (7 - n)⟩ : Usize) : Result U8) =
      Result.ok ⟨b.bv >>> (7 - n)⟩ := by
    show UScalar.shiftRight _ _ = _
    have : (BitVec.ofNat UScalarTy.Usize.numBits (7 - n)).toNat = 7 - n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    have hv : (⟨BitVec.ofNat _ (7 - n)⟩ : Usize).val = 7 - n := this
    unfold UScalar.shiftRight
    rw [hv, if_pos (by simp only [UScalarTy.numBits]; omega)]; rfl
  simp only [hsh, bind_ok, lift]
  by_cases hb : b.bv.getLsbD (7 - n) = true
  · rw [if_pos hb, if_pos]
    show (⟨b.bv >>> (7 - n) &&& 1#8⟩ : U8) = ⟨1#8⟩
    rw [(bit_test b (7 - n) (by omega)).mpr hb]
  · rw [if_neg hb, if_neg]
    intro h; apply hb; apply (bit_test b (7 - n) (by omega)).mp
    have := congrArg UScalar.bv h; exact this

/-- `l = 8`: stop. -/
theorem loop_eight (b : U8) (l : Usize) (hl : l.val = 8) : leading_ones_loop b l = Result.ok l := by
  rw [leading_ones_loop]
  have : ¬ l < 8#usize := by show ¬ l.val < (8#usize).val; simp [hl]
  rw [if_neg this]

theorem succ_ok (l : Usize) (n : Nat) (hl : l.val = n) (hn : n < 8) :
    ∃ l1 : Usize, l + 1#usize = Result.ok l1 ∧ l1.val = n + 1 := by
  have h := tryMk_ok (ty := .Usize) (n := l.val + (1#usize).val) (by
    have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    simp [UScalarTy.numBits] at this ⊢; simp [hl]; omega)
  obtain ⟨z, hz, hzv⟩ := h
  exact ⟨z, hz, by rw [hzv, hl]; simp⟩

/-! ## The whole function -/

/-- How the result sits in registers: `X0` holds the `usize`. -/
def res (s : ArmState) (v : Usize) : Prop := (read_gpr 64 0#5 s).toNat = v.val

macro "sfacts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceMul, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
    write_pstate, write_pc, BitVec.add_zero] <;> (try assumption) <;> (try rfl)))

set_option hygiene false in
/-- One step at word `k` with instruction `x` (its definition is unfolded and executed). -/
macro "xstep " k:num d:ident x:ident : tactic => `(tactic| (
  apply Reaches.step
  rw [stepi_at hc $k (by decide) (by sfacts) (by sfacts) (by sfacts) $d]
  conv => enter [1]; simp [$x:ident, exec_inst, state_simp_rules, hpc', BitVec.add_assoc,
    ← BitVec.getLsbD_eq_getElem, BitVec.lsb]))

/-- The leaf return with result register `X0 = v`, from `s` with only `X0`, `X8`, flags and pc
    written. -/
theorem finish {e : BitVec 64} {s s' : ArmState} {l : Usize} (herr : read_err s' = StateError.None)
    (hpc : read_pc s' = read_gpr 64 30#5 s)
    (hgpr : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 8#5 → read_gpr 64 k s' = read_gpr 64 k s)
    (hcode : ∀ a, fetch_inst a s' = fetch_inst a s) (hmem : ∀ a, read_mem a s' = read_mem a s)
    (hres : (read_gpr 64 0#5 s').toNat = l.val) :
    Reaches s' (Outcome s 0 e [] res (Result.ok l)) :=
  Reaches.here (Or.inl ⟨l, rfl, Returns.leaf herr hpc
    (fun k hk => hgpr k (by intro e; subst e; simp at hk) (by intro e; subst e; simp at hk))
    hcode hmem, hres⟩)

macro "fin" : tactic => `(tactic| (
  refine finish (by sfacts) (by sfacts)
    (fun k h0 h8 => by simp (disch := simp [h0, h8]) only [read_gpr, r_of_w_different])
    (fun a => by sfacts) (fun a => by simp only [read_mem_of_w]) ?_
  simp only [read_gpr, BitVec.setWidth_eq]
  try sfacts))

/-- **`leading_ones`, compiled.** From an AAPCS64 entry state whose `x0` holds `b` in its low
    byte (bits 8–63 arbitrary), the run reaches an AAPCS64 (leaf) return with `x0 = v`, where
    the Aeneas `leading_ones b` returns `ok v`. -/
theorem leading_ones_binary (e : BitVec 64) (s : ArmState) (b : U8)
    (hc : WordsAt s e words) (herr : read_err s = StateError.None) (hpc : read_pc s = e)
    (hx0 : (read_gpr 64 0#5 s).setWidth 8 = b.bv) :
    Reaches s (Outcome s 0 e [] res (leading_ones b)) := by
  have hpc' : r StateField.PC s = e := hpc
  have herr' : r StateField.ERR s = StateError.None := herr
  have hbit : ∀ k, k < 8 → (r (StateField.GPR 0#5) s).getLsbD k = b.bv.getLsbD k := by
    intro k hk
    rw [← hx0]; simp [read_gpr, BitVec.getLsbD_setWidth, hk]
  rw [leading_ones]
  have l0 : (0#usize).val = 0 := rfl
  rw [loop_rung b _ 0 l0 (by decide)]
  -- 0x0: tbnz w0, #7
  xstep 0 dec_0 i_0
  rw [hbit 7 (by decide)]
  by_cases h7 : b.bv.getLsbD 7 = true
  swap
  · simp only [h7, ↓reduceIte, show (7 - 0) = 7 from rfl, Bool.false_eq_true]
    xstep 1 dec_4 i_4
    xstep 2 dec_8 i_8
    fin
  simp only [h7, ↓reduceIte, show (7 - 0) = 7 from rfl]
  obtain ⟨l1, hl1, hlv1⟩ := succ_ok _ 0 l0 (by decide)
  simp only [hl1, bind_tc_eq, bind_ok]
  -- 0xc: and w8, w0, #0xff
  xstep 3 dec_c i_c
  -- 0x10: tbnz w8, #6
  rw [loop_rung b l1 1 hlv1 (by decide)]
  xstep 4 dec_10 i_10
  simp only [hbit 6 (by decide)]
  by_cases h6 : b.bv.getLsbD 6 = true
  swap
  · simp only [h6, ↓reduceIte, show (7 - 1) = 6 from rfl, Bool.false_eq_true]
    xstep 5 dec_14 i_14
    xstep 6 dec_18 i_18
    fin
    simp [hlv1]
  simp only [h6, ↓reduceIte, show (7 - 1) = 6 from rfl]
  obtain ⟨l2, hl2, hlv2⟩ := succ_ok l1 1 hlv1 (by decide)
  simp only [hl2, bind_tc_eq, bind_ok]
  -- 0x1c: tbnz w8, #5
  rw [loop_rung b l2 2 hlv2 (by decide)]
  xstep 7 dec_1c i_1c
  simp only [hbit 5 (by decide)]
  by_cases h5 : b.bv.getLsbD 5 = true
  swap
  · simp only [h5, ↓reduceIte, show (7 - 2) = 5 from rfl, Bool.false_eq_true]
    xstep 8 dec_20 i_20
    xstep 9 dec_24 i_24
    fin
    simp [hlv2]
  simp only [h5, ↓reduceIte, show (7 - 2) = 5 from rfl]
  obtain ⟨l3, hl3, hlv3⟩ := succ_ok l2 2 hlv2 (by decide)
  simp only [hl3, bind_tc_eq, bind_ok]
  -- 0x28: tbnz w8, #4
  rw [loop_rung b l3 3 hlv3 (by decide)]
  xstep 10 dec_28 i_28
  simp only [hbit 4 (by decide)]
  by_cases h4 : b.bv.getLsbD 4 = true
  swap
  · simp only [h4, ↓reduceIte, show (7 - 3) = 4 from rfl, Bool.false_eq_true]
    xstep 11 dec_2c i_2c
    xstep 12 dec_30 i_30
    fin
    simp [hlv3]
  simp only [h4, ↓reduceIte, show (7 - 3) = 4 from rfl]
  obtain ⟨l4, hl4, hlv4⟩ := succ_ok l3 3 hlv3 (by decide)
  simp only [hl4, bind_tc_eq, bind_ok]
  -- 0x34: tbnz w8, #3
  rw [loop_rung b l4 4 hlv4 (by decide)]
  xstep 13 dec_34 i_34
  simp only [hbit 3 (by decide)]
  by_cases h3 : b.bv.getLsbD 3 = true
  swap
  · simp only [h3, ↓reduceIte, show (7 - 4) = 3 from rfl, Bool.false_eq_true]
    xstep 14 dec_38 i_38
    xstep 15 dec_3c i_3c
    fin
    simp [hlv4]
  simp only [h3, ↓reduceIte, show (7 - 4) = 3 from rfl]
  obtain ⟨l5, hl5, hlv5⟩ := succ_ok l4 4 hlv4 (by decide)
  simp only [hl5, bind_tc_eq, bind_ok]
  -- 0x40: tbnz w8, #2
  rw [loop_rung b l5 5 hlv5 (by decide)]
  xstep 16 dec_40 i_40
  simp only [hbit 2 (by decide)]
  by_cases h2 : b.bv.getLsbD 2 = true
  swap
  · simp only [h2, ↓reduceIte, show (7 - 5) = 2 from rfl, Bool.false_eq_true]
    xstep 17 dec_44 i_44
    xstep 18 dec_48 i_48
    fin
    simp [hlv5]
  simp only [h2, ↓reduceIte, show (7 - 5) = 2 from rfl]
  obtain ⟨l6, hl6, hlv6⟩ := succ_ok l5 5 hlv5 (by decide)
  simp only [hl6, bind_tc_eq, bind_ok]
  -- 0x4c: tbnz w8, #1
  rw [loop_rung b l6 6 hlv6 (by decide)]
  xstep 19 dec_4c i_4c
  simp only [hbit 1 (by decide)]
  by_cases h1 : b.bv.getLsbD 1 = true
  swap
  · simp only [h1, ↓reduceIte, show (7 - 6) = 1 from rfl, Bool.false_eq_true]
    xstep 20 dec_50 i_50
    xstep 21 dec_54 i_54
    fin
    simp [hlv6]
  simp only [h1, ↓reduceIte, show (7 - 6) = 1 from rfl]
  obtain ⟨l7, hl7, hlv7⟩ := succ_ok l6 6 hlv6 (by decide)
  simp only [hl7, bind_tc_eq, bind_ok]
  -- 0x58: tst w8, #1 ; mov w8, #7 ; cinc x0, x8, ne ; ret
  rw [loop_rung b l7 7 hlv7 (by decide)]
  xstep 22 dec_58 i_58
  xstep 23 dec_5c i_5c
  xstep 24 dec_60 i_60
  xstep 25 dec_64 i_64
  have hz : (DPI.update_logical_imm_pstate
      (setWidth 32 (r (StateField.GPR 0#5) s) &&& 255#32 &&& 1#32)).z =
      if b.bv.getLsbD 0 = true then 0#1 else 1#1 := by
    rw [← hbit 0 (by decide)]
    simp only [DPI.update_logical_imm_pstate, make_pstate, zero_flag_spec]
    rw [BitVec.getLsbD_eq_getElem (show 0 < 64 by decide)]
    by_cases h : (r (StateField.GPR 0#5) s)[0] = true
    · rw [if_pos h, if_neg]
      intro e; have := congrArg (fun x : BitVec 32 => x.getLsbD 0) e
      simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, h] at this
    · rw [if_neg h, if_pos]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases j0 : j = 0
      · subst j0; simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, h]
      · simp [BitVec.getLsbD_and, j0]
  rw [hz]
  by_cases h0 : b.bv.getLsbD 0 = true
  · simp only [h0, ↓reduceIte, show (7 - 7) = 0 from rfl, show ¬ (0#1 : BitVec 1) = 1#1 by decide]
    obtain ⟨l8, hl8, hlv8⟩ := succ_ok l7 7 hlv7 (by decide)
    simp only [hl8, bind_tc_eq, bind_ok, loop_eight b l8 hlv8]
    fin
    simp [hlv8]
  · simp only [h0, ↓reduceIte, show (7 - 7) = 0 from rfl, Bool.false_eq_true]
    fin
    simp [hlv7]

end BinarySpike.LeadingOnes
