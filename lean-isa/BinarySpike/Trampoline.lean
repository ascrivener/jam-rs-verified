import BinarySpike.DecodeLe
import BinarySpike.Code.Trampoline
import RecompArm64.Templates.MiscWord

/-!
# The runtime's entry trampoline, over LNSym (binary spike, Phase 2)

`jam_trampoline(bases: *const [u64; 4], call_addr: u64)` in `crates/jam-recomp-native`
(`Code/Trampoline.lean`, 22 words), with `bases = [PVM region, page table, djump table, context]`:

```
 0: stp x29, x30, [sp, #-96]!   ; frame record, then the callee-saved registers
 4: mov x29, sp
 8: stp x19, x20, [sp, #16] … 18: stp x27, x28, [sp, #80]
1c: ldp x20, x21, [x0]          ; X20, X21 := bases[0], bases[1]
20: ldp x22, x23, [x0, #16]     ; X22, X23 := bases[2], bases[3]
24: mov x9, sp
28: str x9, [x23, #160]         ; context word 20 := the frame's address
2c: adr x24, 0x34               ; X24 := exitAddr (label 1)
30: br  x1                      ; to the entry stub
34: ldr x9, [x23, #160]         ; label 1: the frame's address, from context word 20
38: mov sp, x9
3c: ldp x19, x20, [sp, #16] … 4c: ldp x27, x28, [sp, #80]
50: ldp x29, x30, [sp], #96
54: ret
```

* `tramp_enter`: from an AAPCS64 entry, the run reaches `call_addr` with X20–X23 the four bases,
  X24 = `e + 52` (exitAddr), the 96-byte frame below the entry `sp` holding the caller's x29, x30,
  x19–x28 (`Saved`), context word 20 = the frame's address, and every other memory byte and the
  code unchanged.
* `tramp_return`: from any state at `e + 52` with X23 = the context base, context word 20 and the
  frame intact, the run returns to the caller (AAPCS64): pc = the entry x30, `sp` and x19–x29
  restored, memory and code as the native code left them. It assumes nothing about `sp` or any
  other register at exitAddr: the native code may clobber them.

Neither half assumes anything about the native code. Composed with the runtime's call clause
(docs/spike-binary.md §6): at the first arrival at exitAddr the core gives X23 = the context base
(`Fixed`) and every byte outside `L.Writable` unchanged (`Segment`); context word 20 is outside it,
and so is the frame, given that at each native call the trampoline's 96-byte frame is disjoint from
the Writable region (the PVM region and context words 0–19; an OS non-overlap fact, trusted).
-/

namespace BinarySpike.Trampoline

open BitVec BinarySpike.DecodeLe

/-! ## Memory lemmas -/

/-- Two states agree on `n` bytes from `a`: they agree on the `n`-byte read. -/
theorem rmb_congr_on {s s' : ArmState} (n : Nat) (a : BitVec 64)
    (h : ∀ k, k < n → read_mem (a + BitVec.ofNat 64 k) s' = read_mem (a + BitVec.ofNat 64 k) s) :
    read_mem_bytes n a s' = read_mem_bytes n a s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [read_mem_bytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    rw [h0, ih (a + 1#64) fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]]

/-- A 16-byte store leaves a 16-byte read at least 16 bytes away (mod 2^64) alone. -/
theorem rmb16_write_other (s : ArmState) (a b : BitVec 64) (v : BitVec (16 * 8))
    (h : ∀ k, k < 16 → 16 ≤ (a + BitVec.ofNat 64 k - b).toNat) :
    read_mem_bytes 16 a (write_mem_bytes 16 b v s) = read_mem_bytes 16 a s :=
  rmb_congr_on 16 a fun k hk => PVMLemmas.read_mem_write_mem_bytes_ne 16 _ b v s (h k hk)

/-- An `n`-byte store leaves a 16-byte read at least `n` bytes past it (mod 2^64) alone. -/
theorem rmb16_write_other' (s : ArmState) (n : Nat) (a b : BitVec 64) (v : BitVec (n * 8))
    (h : ∀ k, k < 16 → n ≤ (a + BitVec.ofNat 64 k - b).toNat) :
    read_mem_bytes 16 a (write_mem_bytes n b v s) = read_mem_bytes 16 a s :=
  rmb_congr_on 16 a fun k hk => PVMLemmas.read_mem_write_mem_bytes_ne n _ b v s (h k hk)

theorem readWord_w (s : ArmState) (fld : StateField) (x : state_value fld) (a : BitVec 64) :
    Recomp.Arm64.isa.readWord (w fld x s) a = Recomp.Arm64.isa.readWord s a :=
  Recomp.Arm64.Misc.readWord_congr fun _ _ => read_mem_of_w

/-- The `toNat` of a read of `n + m` bytes splits after the low `m` bytes. -/
theorem rmb_add_toNat (s : ArmState) (n m : Nat) (a : BitVec 64) :
    (read_mem_bytes (n + m) a s).toNat =
      (read_mem_bytes m a s).toNat + 2 ^ (8 * m) * (read_mem_bytes n (a + BitVec.ofNat 64 m) s).toNat := by
  induction m generalizing a with
  | zero => simp [read_mem_bytes]
  | succ m ih =>
    show (read_mem_bytes ((n + m) + 1) a s).toNat = _
    rw [PVMLemmas.read_mem_bytes_succ, ih, PVMLemmas.read_mem_bytes_succ,
      show a + 1#64 + BitVec.ofNat 64 m = a + BitVec.ofNat 64 (m + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]
    rw [show 8 * (m + 1) = 8 + 8 * m by omega, pow_add]; ring

/-- The low and high words of a 16-byte read are the core's words at `a` and `a + 8`. -/
theorem rmb16_lo (s : ArmState) (a : BitVec 64) :
    extractLsb' 0 64 (read_mem_bytes 16 a s) = Recomp.Arm64.target.isa.readWord s a := by
  rw [Recomp.Arm64.Misc.readWord_eq_bytes]
  apply BitVec.eq_of_toNat_eq
  have h := rmb_add_toNat s 8 8 a
  have h8 := (read_mem_bytes 8 a s).isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [show (16 : Nat) = 8 + 8 from rfl, h]
  simp only [show 8 * 8 = 64 from rfl] at h8 ⊢
  omega

theorem rmb16_hi (s : ArmState) (a : BitVec 64) :
    extractLsb' 64 64 (read_mem_bytes 16 a s) = Recomp.Arm64.target.isa.readWord s (a + 8#64) := by
  rw [Recomp.Arm64.Misc.readWord_eq_bytes]
  apply BitVec.eq_of_toNat_eq
  have h := rmb_add_toNat s 8 8 a
  have h8 := (read_mem_bytes 8 a s).isLt
  have h8' := (read_mem_bytes 8 (a + 8#64) s).isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (16 : Nat) = 8 + 8 from rfl, h]
  simp only [show 8 * 8 = 64 from rfl, BitVec.ofNat_eq_ofNat] at h8 h8' ⊢
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h8, Nat.zero_add,
    Nat.mod_eq_of_lt h8']

/-- Memory writes commute with register, pc, flag and error writes. -/
theorem write_mem_w (a : BitVec 64) (v : BitVec 8) (fld : StateField) (x : state_value fld)
    (s : ArmState) : write_mem a v (w fld x s) = w fld x (write_mem a v s) := by
  cases fld <;> simp only [write_mem, w, write_base_gpr, write_base_sfp, write_base_pc,
    write_base_flag, write_base_error]

theorem wmb_w (n : Nat) (a : BitVec 64) (v : BitVec (n * 8)) (fld : StateField)
    (x : state_value fld) (s : ArmState) :
    write_mem_bytes n a v (w fld x s) = w fld x (write_mem_bytes n a v s) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih => simp only [write_mem_bytes, write_mem_w, ih]

/-! ## The instructions' semantics -/

section sem
variable (s : ArmState)

theorem ex_0 (ha : CheckSPAlignment s) : exec_inst i_0 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 31#5) (r (StateField.GPR 31#5) s + 18446744073709551520#64)
        (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 18446744073709551520#64)
          (r (StateField.GPR 30#5) s ++ r (StateField.GPR 29#5) s) s)) := by
  simp [i_0, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_4 : exec_inst i_4 s =
    w (StateField.GPR 29#5) (r (StateField.GPR 31#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_4, exec_inst, state_simp_rules]

theorem ex_8 (ha : CheckSPAlignment s) : exec_inst i_8 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 16#64)
        (r (StateField.GPR 20#5) s ++ r (StateField.GPR 19#5) s) s) := by
  simp [i_8, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_c (ha : CheckSPAlignment s) : exec_inst i_c s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 32#64)
        (r (StateField.GPR 22#5) s ++ r (StateField.GPR 21#5) s) s) := by
  simp [i_c, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_10 (ha : CheckSPAlignment s) : exec_inst i_10 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 48#64)
        (r (StateField.GPR 24#5) s ++ r (StateField.GPR 23#5) s) s) := by
  simp [i_10, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_14 (ha : CheckSPAlignment s) : exec_inst i_14 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 64#64)
        (r (StateField.GPR 26#5) s ++ r (StateField.GPR 25#5) s) s) := by
  simp [i_14, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_18 (ha : CheckSPAlignment s) : exec_inst i_18 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 16 (r (StateField.GPR 31#5) s + 80#64)
        (r (StateField.GPR 28#5) s ++ r (StateField.GPR 27#5) s) s) := by
  simp [i_18, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_1c : exec_inst i_1c s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 21#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 0#5) s) s))
        (w (StateField.GPR 20#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 0#5) s) s)) s)) := by
  simp [i_1c, exec_inst, state_simp_rules, ldst_read, BitVec.lsb]

theorem ex_20 : exec_inst i_20 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 23#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 0#5) s + 16#64) s))
        (w (StateField.GPR 22#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 0#5) s + 16#64) s)) s)) := by
  simp [i_20, exec_inst, state_simp_rules, ldst_read, BitVec.lsb]

theorem ex_24 : exec_inst i_24 s =
    w (StateField.GPR 9#5) (r (StateField.GPR 31#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_24, exec_inst, state_simp_rules]

theorem ex_28 : exec_inst i_28 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (write_mem_bytes 8 (r (StateField.GPR 23#5) s + 160#64) (r (StateField.GPR 9#5) s) s) := by
  simp [i_28, exec_inst, state_simp_rules, ldst_read, BitVec.lsb]

theorem ex_2c : exec_inst i_2c s =
    w StateField.PC (r StateField.PC s + 4#64) (w (StateField.GPR 24#5) (r StateField.PC s + 8#64) s) := by
  simp [i_2c, exec_inst, state_simp_rules]

theorem ex_30 : exec_inst i_30 s = w StateField.PC (r (StateField.GPR 1#5) s) s := by
  simp [i_30, exec_inst, state_simp_rules]

theorem ex_34 : exec_inst i_34 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 9#5) (read_mem_bytes 8 (r (StateField.GPR 23#5) s + 160#64) s) s) := by
  simp [i_34, exec_inst, state_simp_rules, ldst_read, BitVec.lsb]

theorem ex_38 : exec_inst i_38 s =
    w (StateField.GPR 31#5) (r (StateField.GPR 9#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_38, exec_inst, state_simp_rules]

theorem ex_3c (ha : CheckSPAlignment s) : exec_inst i_3c s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 20#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 16#64) s))
        (w (StateField.GPR 19#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 16#64) s)) s)) := by
  simp [i_3c, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_40 (ha : CheckSPAlignment s) : exec_inst i_40 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 22#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 32#64) s))
        (w (StateField.GPR 21#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 32#64) s)) s)) := by
  simp [i_40, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_44 (ha : CheckSPAlignment s) : exec_inst i_44 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 24#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 48#64) s))
        (w (StateField.GPR 23#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 48#64) s)) s)) := by
  simp [i_44, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_48 (ha : CheckSPAlignment s) : exec_inst i_48 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 26#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 64#64) s))
        (w (StateField.GPR 25#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 64#64) s)) s)) := by
  simp [i_48, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_4c (ha : CheckSPAlignment s) : exec_inst i_4c s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 28#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 80#64) s))
        (w (StateField.GPR 27#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s + 80#64) s)) s)) := by
  simp [i_4c, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_50 (ha : CheckSPAlignment s) : exec_inst i_50 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 31#5) (r (StateField.GPR 31#5) s + 96#64)
        (w (StateField.GPR 30#5) (extractLsb' 64 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s) s))
          (w (StateField.GPR 29#5) (extractLsb' 0 64 (read_mem_bytes 16 (r (StateField.GPR 31#5) s) s)) s))) := by
  simp [i_50, exec_inst, state_simp_rules, ldst_read, BitVec.lsb, ha]

theorem ex_54 : exec_inst i_54 s = w StateField.PC (r (StateField.GPR 30#5) s) s := by
  simp [i_54, exec_inst, state_simp_rules]

end sem

/-! ## The entry half -/

/-- The frame's six 16-byte slots, from `F = sp₀ − 96`, hold the caller's x29/x30, x19/x20, …,
    x27/x28. -/
def Saved (s₀ s : ArmState) (F : BitVec 64) : Prop :=
  read_mem_bytes 16 F s = r (StateField.GPR 30#5) s₀ ++ r (StateField.GPR 29#5) s₀ ∧
  read_mem_bytes 16 (F + 16#64) s = r (StateField.GPR 20#5) s₀ ++ r (StateField.GPR 19#5) s₀ ∧
  read_mem_bytes 16 (F + 32#64) s = r (StateField.GPR 22#5) s₀ ++ r (StateField.GPR 21#5) s₀ ∧
  read_mem_bytes 16 (F + 48#64) s = r (StateField.GPR 24#5) s₀ ++ r (StateField.GPR 23#5) s₀ ∧
  read_mem_bytes 16 (F + 64#64) s = r (StateField.GPR 26#5) s₀ ++ r (StateField.GPR 25#5) s₀ ∧
  read_mem_bytes 16 (F + 80#64) s = r (StateField.GPR 28#5) s₀ ++ r (StateField.GPR 27#5) s₀

theorem sub96 (v : BitVec 64) : v + 18446744073709551520#64 = v - 96#64 := by
  rw [BitVec.sub_eq_add_neg]; congr 1

/-- Reads of `w` at another field, of the error field, and of code. -/
macro "tfacts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    fetch_inst_of_write_mem_bytes, r_of_write_mem_bytes, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceMul, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    <;> (try assumption) <;> (try rfl)))

set_option hygiene false in
/-- One trampoline step at word `k`; `ha` discharges `sp` alignment where the instruction needs it. -/
macro "tstep " k:num d:ident x:term : tactic => `(tactic| (
  apply Reaches.step
  rw [stepi_at hc $k (by decide) (by tfacts) (by tfacts) (by tfacts) $d, $x:term]
  try simp (disch := simp) only [r_of_w_same, r_of_w_different, BitVec.add_assoc,
    BitVec.reduceAdd, w_of_w_shadow, read_mem_bytes_of_w, r_of_write_mem_bytes]))

theorem off_ne (F : BitVec 64) (i j : Nat) (hij : i ≠ j) (hi : i < 6) (hj : j < 6) (k : Nat)
    (hk : k < 16) :
    16 ≤ (F + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 k - (F + BitVec.ofNat 64 (16 * j))).toNat := by
  have := F.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases Nat.lt_or_gt_of_ne hij with h | h <;> omega

theorem out_ne (F a : BitVec 64) (j : Nat) (hj : j < 6) (ha : 96 ≤ (a - F).toNat) :
    16 ≤ (a - (F + BitVec.ofNat 64 (16 * j))).toNat := by
  have := F.isLt; have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢
  omega

theorem chk_of {S : ArmState} (h : (r (StateField.GPR 31#5) S).toNat % 16 = 0) :
    CheckSPAlignment S := by
  simp only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq]; exact aligned_of h

set_option hygiene false in
/-- The alignment side condition at a state whose `sp` normalises to `F`. -/
macro "spal" : tactic => `(tactic| (
  apply chk_of
  try simp (disch := simp) only [r_of_w_different, r_of_w_same, r_of_write_mem_bytes, sub96]
  first | exact hFal | exact hal))

set_option hygiene false in
/-- Disjointness side conditions (16-byte accesses vs the frame slots), by `omega` on `toNat`. -/
macro "djd" : tactic => `(tactic| (
  intro k hk
  have h1 := hdisj k (by omega)
  have h2 := hdisj (k + 16) (by omega)
  have := F.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
  omega))

/-- Disjointness of two frame slots, by `omega` on `toNat`. -/
macro "djF" : tactic => `(tactic| (
  intro k hk
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega))

/-- The context base, as the trampoline reads it from the bases array: `bases[3]`. -/
abbrev ctxB (s : ArmState) : BitVec 64 :=
  Recomp.Arm64.target.isa.readWord s (r (StateField.GPR 0#5) s + 24#64)

set_option hygiene false in
/-- Disjointness of a frame slot from context word 20, by `omega` on `toNat`. -/
macro "djc" : tactic => `(tactic| (
  intro k hk
  have c0 := hctx 0 (by omega); have c1 := hctx 1 (by omega); have c2 := hctx 2 (by omega)
  have c3 := hctx 3 (by omega); have c4 := hctx 4 (by omega); have c5 := hctx 5 (by omega)
  have c6 := hctx 6 (by omega); have c7 := hctx 7 (by omega)
  have := F.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at c0 c1 c2 c3 c4 c5 c6 c7 ⊢
  omega))

/-- **Entry half.** From an AAPCS64 entry state at the trampoline (`x0` = the bases array, `x1` =
    the call address, `sp` 16-aligned, the array's 32 bytes and context word 20 outside the 96
    bytes below `sp`), the run reaches the call address with the four bases in X20–X23, X24 =
    `e + 52` (exitAddr), `sp` 96 lower, the frame `Saved`, context word 20 = the frame's address,
    the code unchanged, and every other byte unchanged. -/
theorem tramp_enter (e : BitVec 64) (s : ArmState) (hc : WordsAt s e words)
    (herr : read_err s = StateError.None) (hpc : read_pc s = e) (hal : (sp s).toNat % 16 = 0)
    (hdisj : ∀ k, k < 32 → 96 ≤ (read_gpr 64 0#5 s + BitVec.ofNat 64 k - (sp s - 96#64)).toNat)
    (hctx : ∀ k, k < 8 → 96 ≤ (ctxB s + 160#64 + BitVec.ofNat 64 k - (sp s - 96#64)).toNat) :
    Reaches s (fun s' => read_err s' = StateError.None ∧ read_pc s' = read_gpr 64 1#5 s ∧
      read_gpr 64 20#5 s' = Recomp.Arm64.target.isa.readWord s (read_gpr 64 0#5 s) ∧
      read_gpr 64 21#5 s' = Recomp.Arm64.target.isa.readWord s (read_gpr 64 0#5 s + 8#64) ∧
      read_gpr 64 22#5 s' = Recomp.Arm64.target.isa.readWord s (read_gpr 64 0#5 s + 16#64) ∧
      read_gpr 64 23#5 s' = ctxB s ∧
      read_gpr 64 24#5 s' = e + 52#64 ∧ sp s' = sp s - 96#64 ∧
      Recomp.Arm64.target.isa.readWord s' (ctxB s + 160#64) = sp s - 96#64 ∧
      (∀ a, fetch_inst a s' = fetch_inst a s) ∧
      (∀ a, 96 ≤ (a - (sp s - 96#64)).toNat → 8 ≤ (a - (ctxB s + 160#64)).toNat →
        read_mem a s' = read_mem a s) ∧
      Saved s s' (sp s - 96#64)) := by
  have hcode : ∀ a, fetch_inst a s = fetch_inst a s := fun _ => rfl
  have hpc' : r StateField.PC s = e := hpc
  have hsp : sp s = r (StateField.GPR 31#5) s := by simp [sp, read_gpr]
  simp only [hsp, read_gpr, BitVec.setWidth_eq] at hdisj hal hctx ⊢
  have hFal : (r (StateField.GPR 31#5) s - 96#64).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  tstep 0 dec_0 (ex_0 _ (by spal))
  try simp only [sub96, hpc']
  tstep 1 dec_4 ex_4
  tstep 2 dec_8 (ex_8 _ (by spal))
  tstep 3 dec_c (ex_c _ (by spal))
  tstep 4 dec_10 (ex_10 _ (by spal))
  tstep 5 dec_14 (ex_14 _ (by spal))
  tstep 6 dec_18 (ex_18 _ (by spal))
  tstep 7 dec_1c ex_1c
  tstep 8 dec_20 ex_20
  tstep 9 dec_24 ex_24
  tstep 10 dec_28 ex_28
  tstep 11 dec_2c ex_2c
  tstep 12 dec_30 ex_30
  apply Reaches.here
  simp only [wmb_w, read_mem_bytes_of_w]
  generalize hF : r (StateField.GPR 31#5) s - 96#64 = F at *
  simp (disch := djd) only [rmb16_write_other, rmb16_hi, rmb16_lo]
  have hx24 : r (StateField.GPR 0#5) s + 16#64 + 8#64 = r (StateField.GPR 0#5) s + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  simp only [hx24, ctxB] at hctx ⊢
  generalize hCB : Recomp.Arm64.isa.readWord s (r (StateField.GPR 0#5) s + 24#64) = CB at *
  have hFlt := F.isLt
  refine ⟨by tfacts, by tfacts, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a => by tfacts, fun a ha hb => ?_, ?_⟩
  · simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]
  · simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]
  · simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]
  · simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]
  · simp (disch := simp) only [read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]
  · simp (disch := simp) only [sp, read_gpr, r_of_w_different, r_of_w_same, BitVec.setWidth_eq]
  · simp only [readWord_w]; exact Recomp.Arm64.Misc.readWord_write_same _ _ _
  · simp only [read_mem_of_w]
    have hb' : ∀ c : Nat, c ≤ 80 → 16 ≤ (a - (F + BitVec.ofNat 64 c)).toNat := fun c hc => by
      have := a.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢; omega
    rw [PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ hb,
      PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (hb' 80 (by omega)),
      PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (hb' 64 (by omega)),
      PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (hb' 48 (by omega)),
      PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (hb' 32 (by omega)),
      PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (hb' 16 (by omega)),
      PVMLemmas.read_mem_write_mem_bytes_ne _ _ _ _ _ (by simpa using hb' 0 (by omega))]
  · simp only [Saved, read_mem_bytes_of_w]
    simp (disch := djc) only [rmb16_write_other']
    simp only [read_mem_bytes_write_mem_bytes_16, _root_.and_self]

/-! ## The return half -/

theorem bv5_cases (k : BitVec 5) (h1 : 19 ≤ k.toNat) (h2 : k.toNat ≤ 29) :
    k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 ∨
      k = 27#5 ∨ k = 28#5 ∨ k = 29#5 := by
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  rw [hk]
  generalize k.toNat = n at h1 h2
  interval_cases n <;> simp

/-- **Return half.** From any state at exitAddr (`e + 52`) with X23 = the context base `cb`,
    context word 20 = `F` (the frame address the entry half stored, `sp₀ − 96`) and the frame as
    the entry half left it (`Saved`), the run returns to the trampoline's caller: pc = the entry
    x30, `sp` = `sp₀`, x19–x29 as at entry; the code and all memory as at exitAddr. Nothing is
    assumed about `sp` or any other register at exitAddr. -/
theorem tramp_return (e cb : BitVec 64) (s₀ s : ArmState) (hc : WordsAt s e words)
    (herr : read_err s = StateError.None) (hpc : read_pc s = e + 52#64)
    (hal : (sp s₀).toNat % 16 = 0) (hx23 : read_gpr 64 23#5 s = cb)
    (hsw : Recomp.Arm64.target.isa.readWord s (cb + 160#64) = sp s₀ - 96#64)
    (hsv : Saved s₀ s (sp s₀ - 96#64)) :
    Reaches s (fun s' => read_err s' = StateError.None ∧ read_pc s' = read_gpr 64 30#5 s₀ ∧
      sp s' = sp s₀ ∧
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 29 → read_gpr 64 k s' = read_gpr 64 k s₀) ∧
      (∀ a, fetch_inst a s' = fetch_inst a s) ∧ (∀ a, read_mem a s' = read_mem a s)) := by
  have hcode : ∀ a, fetch_inst a s = fetch_inst a s := fun _ => rfl
  have hpc' : r StateField.PC s = e + 52#64 := hpc
  rw [Recomp.Arm64.Misc.readWord_eq_bytes] at hsw
  simp only [sp, read_gpr, BitVec.setWidth_eq] at hal hsv hx23 hsw ⊢
  have hFal : (r (StateField.GPR 31#5) s₀ - 96#64).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hsv
  tstep 13 dec_34 ex_34
  try simp only [hpc']
  simp only [hx23, hsw]
  tstep 14 dec_38 ex_38
  tstep 15 dec_3c (ex_3c _ (by spal))
  tstep 16 dec_40 (ex_40 _ (by spal))
  tstep 17 dec_44 (ex_44 _ (by spal))
  tstep 18 dec_48 (ex_48 _ (by spal))
  tstep 19 dec_4c (ex_4c _ (by spal))
  tstep 20 dec_50 (ex_50 _ (by spal))
  tstep 21 dec_54 ex_54
  apply Reaches.here
  simp only [read_mem_bytes_of_w, v0, v1, v2, v3, v4, v5, ext_lo, ext_hi]
  refine ⟨by tfacts, by tfacts, ?_, fun k h1 h2 => ?_, fun a => by tfacts,
    fun a => by simp only [read_mem_of_w]⟩
  · simp (disch := simp) only [r_of_w_different, r_of_w_same, BitVec.sub_add_cancel]
  · rcases bv5_cases k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := simp) only [r_of_w_different, r_of_w_same]

/-! ## The saved-`sp` slot is outside what native code may write -/

/-- Context word 20 (bytes `ctxBase + 160 … + 167`, where `tramp_enter` saves the frame's address)
    is outside the context part of `Layout.Writable`: native code may write only context words
    `0 … ctxWords - 1 = 19`. Widening `RecompilerCore.ctxWords` past 20 breaks this lemma, and so
    the build. (The PVM-region part of `Writable` excludes the slot by the bases' non-overlap.) -/
theorem ctx_slot_not_writable (L : RecompilerCore.Layout) (k : Nat) (hk : k < 8) :
    ¬ ((L.ctxBase + BitVec.ofNat 64 (160 + k)) - L.ctxBase).toNat < 8 * RecompilerCore.ctxWords := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [RecompilerCore.ctxWords]; omega

end BinarySpike.Trampoline
