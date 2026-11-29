import PVM.Exec
import PVM.Logic.Bits
import Spec.JamPvm.Operands
import Mathlib.Tactic

/-! # Characterisations of jam-lean's register arithmetic (GP v0.8.1 §A.5)

The paper's ALU formulas (`PVM.Exec.threeRegAlu` and friends) are over $\mathbb{N}$ and $\mathbb{Z}$ and use its
helper functions: $\mathcal{Z}_8$, $\mathcal{Z}_8^{-1}$, bitwise operations on $\mathcal{B}_8$, rotations, rtz and
smod. The lemmas here restate each helper in standard terms (balanced and Euclidean residues,
`Int.tdiv`/`Int.tmod`, arithmetic shifts, `BitVec` operations) for register values $< 2^{64}$. The
refinement proofs use only these, never jam-lean's definitions. -/

namespace Spec.Pvm

open PVM PVM.Num PVM.Exec

/-! ## Signed readings -/

/-- $\mathcal{Z}_8(a)$ for $a < 2^{64}$ is the balanced residue of $a$ modulo $2^{64}$. -/
theorem s64_eq (a : Nat) (h : a < 2 ^ 64) : s64 a = Int.bmod a (2 ^ 64) := by
  simp only [s64, signed]
  rw [Int.bmod_def]
  have : (a : Int) % (2 ^ 64 : Nat) = a := Int.emod_eq_of_lt (by omega) (by omega)
  push_cast at this ⊢
  rw [this]
  split <;> split <;> omega

/-- $\mathcal{Z}_8^{-1}(z) = z \bmod 2^{64}$ (Euclidean residue). -/
theorem u64_eq (z : Int) : u64 z = (z % 2 ^ 64).toNat := by
  simp only [u64, unsigned]
  congr 1
  rw [Int.add_emod]; simp

/-! ## rtz, smod and floor shifts -/

/-- rtz is truncating division. -/
theorem divRtz_eq (a b : Int) : divRtz a b = a.tdiv b := rfl

/-- $\text{smod}(a, b) = \text{sgn}(a) (|a| \bmod |b|)$ is the truncating remainder, for $b \ne 0$. -/
theorem smod_eq (a b : Int) (hb : b ≠ 0) : smod a b = a.tmod b := by
  simp only [smod, hb, ite_false]
  rcases a with (_ | m) | m <;> rcases b with n | n <;>
    simp [Int.sign, Int.tmod, Int.natAbs_negSucc] <;> norm_cast

/-- $\lfloor a / 2^s \rfloor$ is the arithmetic shift. -/
theorem floorShift_eq (a : Int) (s : Nat) : floorShift a s = a >>> s := by
  rw [floorShift, Int.shiftRight_eq_div_pow, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  norm_cast

/-! ## Bitwise operations on $\mathcal{B}_8$ -/

/-- Bit `i` of a bitwise result is `f` of the operands' bits, below 64. -/
theorem testBit_bitwise (f : Bool → Bool → Bool) (a b i : Nat) :
    (bitwise f a b).testBit i = (decide (i < 64) && f (a.testBit i) (b.testBit i)) := by
  simp only [bitwise, Num.testBit_ofBits, Num.bit_eq_testBit]

/-- `bitwise f` is `f` applied bit by bit to the 64-bit vectors of the operands. -/
theorem bitwise_eq_bv (f : Bool → Bool → Bool) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hg : ∀ x y i, (g x y).getLsbD i = (decide (i < 64) && f (x.getLsbD i) (y.getLsbD i)))
    (a b : Nat) (_ha : a < 2 ^ 64) (_hb : b < 2 ^ 64) :
    bitwise f a b = (g (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitwise, BitVec.testBit_toNat, hg, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  by_cases hi : i < 64 <;> simp only [hi, decide_true, decide_false, Bool.true_and, Bool.false_and]

theorem bitwise_and (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitwise (· && ·) a b = (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b).toNat :=
  bitwise_eq_bv (· && ·) (· &&& ·) (fun x y i => by
    by_cases hi : i < 64
    · simp [hi, BitVec.getLsbD_and, BitVec.getLsbD_not, ← BitVec.getLsbD_eq_getElem]
    · simp [hi, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]) a b ha hb

theorem bitwise_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitwise (· || ·) a b = (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).toNat :=
  bitwise_eq_bv (· || ·) (· ||| ·) (fun x y i => by
    by_cases hi : i < 64
    · simp [hi, BitVec.getLsbD_or, BitVec.getLsbD_not, ← BitVec.getLsbD_eq_getElem]
    · simp [hi, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]) a b ha hb

theorem bitwise_xor (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitwise (· ^^ ·) a b = (BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b).toNat :=
  bitwise_eq_bv (· ^^ ·) (· ^^^ ·) (fun x y i => by
    by_cases hi : i < 64
    · simp [hi, BitVec.getLsbD_xor, BitVec.getLsbD_not, ← BitVec.getLsbD_eq_getElem]
    · simp [hi, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]) a b ha hb

theorem bitwise_andInv (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitwise (fun x y => x && !y) a b = (BitVec.ofNat 64 a &&& ~~~BitVec.ofNat 64 b).toNat :=
  bitwise_eq_bv (fun x y => x && !y) (fun x y => x &&& ~~~y) (fun x y i => by
    by_cases hi : i < 64
    · simp [hi, BitVec.getLsbD_and, BitVec.getLsbD_not, ← BitVec.getLsbD_eq_getElem]
    · simp [hi, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]) a b ha hb

theorem bitwise_orInv (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitwise (fun x y => x || !y) a b = (BitVec.ofNat 64 a ||| ~~~BitVec.ofNat 64 b).toNat :=
  bitwise_eq_bv (fun x y => x || !y) (fun x y => x ||| ~~~y) (fun x y i => by
    by_cases hi : i < 64
    · simp [hi, BitVec.getLsbD_or, BitVec.getLsbD_not, ← BitVec.getLsbD_eq_getElem]
    · simp [hi, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]) a b ha hb

theorem bitwise_xnor (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitwise (fun x y => !(x ^^ y)) a b = (~~~(BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b)).toNat :=
  bitwise_eq_bv (fun x y => !(x ^^ y)) (fun x y => ~~~(x ^^^ y)) (fun x y i => by
    by_cases hi : i < 64
    · simp [hi, BitVec.getLsbD_xor, BitVec.getLsbD_not, ← BitVec.getLsbD_eq_getElem]
    · simp [hi, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]) a b ha hb

/-! ## Rotations -/

/-- Rotating the low 64 bits left by `s` is `BitVec.rotateLeft` by `s mod 64`. -/
theorem rotl_eq (a s : Nat) (ha : a < 2 ^ 64) :
    rotl 64 a s = ((BitVec.ofNat 64 a).rotateLeft (s % 64)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [rotl, Num.testBit_ofBits, Num.bit_eq_testBit, BitVec.testBit_toNat]
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_rotateLeft]
    have ht : s % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.mod_mod]
    split
    · rw [show (i + 64 - s % 64) % 64 = 64 - s % 64 + i by omega]
      simp [show 64 - s % 64 + i < 64 by omega]
    · rw [show (i + 64 - s % 64) % 64 = i - s % 64 by omega]
      simp [show i - s % 64 < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i)]

/-- Rotating the low 64 bits right by `s` is `BitVec.rotateRight` by `s mod 64`. -/
theorem rotr_eq (a s : Nat) (ha : a < 2 ^ 64) :
    rotr 64 a s = ((BitVec.ofNat 64 a).rotateRight (s % 64)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [rotr, Num.testBit_ofBits, Num.bit_eq_testBit, BitVec.testBit_toNat]
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_rotateRight]
    have ht : s % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.mod_mod]
    split
    · rw [show (i + s) % 64 = s % 64 + i by omega]
      simp [show s % 64 + i < 64 by omega]
    · rw [show (i + s) % 64 = i - (64 - s % 64) by omega]
      simp [show i - (64 - s % 64) < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i)]

/-! ## The 64-bit rows of §A.5.13 -/

section rows
variable (a b d : Nat)
theorem row_add64 : threeRegAlu .add64 a b d = (a + b) % 2 ^ 64 := rfl
theorem row_sub64 : threeRegAlu .sub64 a b d = (a + 2 ^ 64 - b) % 2 ^ 64 := rfl
theorem row_mul64 : threeRegAlu .mul64 a b d = (a * b) % 2 ^ 64 := rfl
theorem row_divU64 : threeRegAlu .divU64 a b d = if b = 0 then 2 ^ 64 - 1 else a / b := rfl
theorem row_divS64 : threeRegAlu .divS64 a b d =
    if b = 0 then 2 ^ 64 - 1
    else if s64 a = -2 ^ 63 ∧ s64 b = -1 then a
    else u64 (divRtz (s64 a) (s64 b)) := rfl
theorem row_remU64 : threeRegAlu .remU64 a b d = if b = 0 then a else a % b := rfl
theorem row_remS64 : threeRegAlu .remS64 a b d =
    if s64 a = -2 ^ 63 ∧ s64 b = -1 then 0 else u64 (smod (s64 a) (s64 b)) := rfl
theorem row_shloL64 : threeRegAlu .shloL64 a b d = (a * 2 ^ (b % 64)) % 2 ^ 64 := rfl
theorem row_shloR64 : threeRegAlu .shloR64 a b d = a / 2 ^ (b % 64) := rfl
theorem row_sharR64 : threeRegAlu .sharR64 a b d = u64 (floorShift (s64 a) (b % 64)) := rfl
theorem row_and : threeRegAlu .and a b d = bitwise (· && ·) a b := rfl
theorem row_xor : threeRegAlu .xor a b d = bitwise (· ^^ ·) a b := rfl
theorem row_or : threeRegAlu .or a b d = bitwise (· || ·) a b := rfl
theorem row_mulUpperSS : threeRegAlu .mulUpperSS a b d = u64 ((s64 a * s64 b).fdiv (2 ^ 64)) := rfl
theorem row_mulUpperUU : threeRegAlu .mulUpperUU a b d = a * b / 2 ^ 64 := rfl
theorem row_mulUpperSU : threeRegAlu .mulUpperSU a b d = u64 ((s64 a * (b : Int)).fdiv (2 ^ 64)) :=
  rfl
theorem row_setLtU : threeRegAlu .setLtU a b d = if a < b then 1 else 0 := by
  simp [threeRegAlu, ofBool]
theorem row_setLtS : threeRegAlu .setLtS a b d = if s64 a < s64 b then 1 else 0 := by
  simp [threeRegAlu, ofBool]
theorem row_cmovIz : threeRegAlu .cmovIz a b d = if b = 0 then a else d := rfl
theorem row_cmovNz : threeRegAlu .cmovNz a b d = if b ≠ 0 then a else d := rfl
theorem row_rotL64 : threeRegAlu .rotL64 a b d = rotl 64 a b := rfl
theorem row_rotR64 : threeRegAlu .rotR64 a b d = rotr 64 a b := rfl
theorem row_andInv : threeRegAlu .andInv a b d = bitwise (fun x y => x && !y) a b := rfl
theorem row_orInv : threeRegAlu .orInv a b d = bitwise (fun x y => x || !y) a b := rfl
theorem row_xnor : threeRegAlu .xnor a b d = bitwise (fun x y => !(x ^^ y)) a b := rfl
theorem row_max : threeRegAlu .max a b d = u64 (max (s64 a) (s64 b)) := rfl
theorem row_maxU : threeRegAlu .maxU a b d = max a b := rfl
theorem row_min : threeRegAlu .min a b d = u64 (min (s64 a) (s64 b)) := rfl
theorem row_minU : threeRegAlu .minU a b d = min a b := rfl
end rows

/-- $\mathcal{Z}_8^{-1}(\mathcal{Z}_8(a)) = a$ for a register value. -/
theorem u64_s64 (a : Nat) (h : a < 2 ^ 64) : u64 (s64 a) = a := by
  rw [u64_eq, s64_eq a h, Int.bmod_def]
  split <;> omega

/-! ## The 32-bit rows of §A.5.13 -/

section rows32
variable (a b d : Nat)
theorem row_add32 : threeRegAlu .add32 a b d = sext 4 ((a + b) % 2 ^ 32) := rfl
theorem row_sub32 : threeRegAlu .sub32 a b d = sext 4 ((a + 2 ^ 32 - b % 2 ^ 32) % 2 ^ 32) := rfl
theorem row_mul32 : threeRegAlu .mul32 a b d = sext 4 ((a * b) % 2 ^ 32) := rfl
theorem row_divU32 : threeRegAlu .divU32 a b d =
    if b % 2 ^ 32 = 0 then 2 ^ 64 - 1 else sext 4 (a % 2 ^ 32 / (b % 2 ^ 32)) := rfl
theorem row_divS32 : threeRegAlu .divS32 a b d =
    if signed 4 (b % 2 ^ 32) = 0 then 2 ^ 64 - 1
    else if signed 4 (a % 2 ^ 32) = -2 ^ 31 ∧ signed 4 (b % 2 ^ 32) = -1 then u64 (signed 4 (a % 2 ^ 32))
    else u64 (divRtz (signed 4 (a % 2 ^ 32)) (signed 4 (b % 2 ^ 32))) := rfl
theorem row_remU32 : threeRegAlu .remU32 a b d =
    if b % 2 ^ 32 = 0 then sext 4 (a % 2 ^ 32) else sext 4 (a % 2 ^ 32 % (b % 2 ^ 32)) := rfl
theorem row_remS32 : threeRegAlu .remS32 a b d =
    if signed 4 (a % 2 ^ 32) = -2 ^ 31 ∧ signed 4 (b % 2 ^ 32) = -1 then 0
    else u64 (smod (signed 4 (a % 2 ^ 32)) (signed 4 (b % 2 ^ 32))) := rfl
theorem row_shloL32 : threeRegAlu .shloL32 a b d = sext 4 ((a * 2 ^ (b % 32)) % 2 ^ 32) := rfl
theorem row_shloR32 : threeRegAlu .shloR32 a b d = sext 4 (a % 2 ^ 32 / 2 ^ (b % 32)) := rfl
theorem row_sharR32 : threeRegAlu .sharR32 a b d =
    u64 (floorShift (signed 4 (a % 2 ^ 32)) (b % 32)) := rfl
theorem row_rotL32 : threeRegAlu .rotL32 a b d = sext 4 (rotl 32 a b) := rfl
theorem row_rotR32 : threeRegAlu .rotR32 a b d = sext 4 (rotr 32 a b) := rfl
end rows32

/-- $\mathcal{Z}_4(a \bmod 2^{32})$ is the balanced residue of $a$ modulo $2^{32}$. -/
theorem s32_eq (a : Nat) : signed 4 (a % 2 ^ 32) = Int.bmod a (2 ^ 32) := by
  simp only [signed]
  rw [Int.bmod_def]
  have : (a : Int) % (2 ^ 32 : Nat) = ((a % 2 ^ 32 : Nat) : Int) := by push_cast; rfl
  push_cast at this ⊢
  rw [this]
  have := Nat.mod_lt a (show 0 < 2 ^ 32 by decide)
  split <;> split <;> omega

/-- Rotating the low 32 bits left by `s` is `BitVec.rotateLeft` by `s mod 32`. -/
theorem rotl32_eq (a s : Nat) :
    rotl 32 a s = ((BitVec.ofNat 32 a).rotateLeft (s % 32)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [rotl, Num.testBit_ofBits, Num.bit_eq_testBit, BitVec.testBit_toNat]
  by_cases hi : i < 32
  · rw [BitVec.getLsbD_rotateLeft]
    have ht : s % 32 < 32 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.mod_mod]
    split
    · rw [show (i + 32 - s % 32) % 32 = 32 - s % 32 + i by omega]
      simp [show 32 - s % 32 + i < 32 by omega]
    · rw [show (i + 32 - s % 32) % 32 = i - s % 32 by omega]
      simp [show i - s % 32 < 32 by omega]
  · simp [hi, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

/-- Rotating the low 32 bits right by `s` is `BitVec.rotateRight` by `s mod 32`. -/
theorem rotr32_eq (a s : Nat) :
    rotr 32 a s = ((BitVec.ofNat 32 a).rotateRight (s % 32)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [rotr, Num.testBit_ofBits, Num.bit_eq_testBit, BitVec.testBit_toNat]
  by_cases hi : i < 32
  · rw [BitVec.getLsbD_rotateRight]
    have ht : s % 32 < 32 := Nat.mod_lt _ (by decide)
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.mod_mod]
    split
    · rw [show (i + s) % 32 = s % 32 + i by omega]
      simp [show s % 32 + i < 32 by omega]
    · rw [show (i + s) % 32 = i - (32 - s % 32) by omega]
      simp [show i - (32 - s % 32) < 32 by omega]
  · simp [hi, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

/-! ## §A.5.10: each two-register-and-immediate row is a three-register row on the named operands -/

theorem imm_addImm32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .addImm32 a b x = some (threeRegAlu .add32 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_andImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .andImm a b x = some (threeRegAlu .and b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_xorImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .xorImm a b x = some (threeRegAlu .xor b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_orImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .orImm a b x = some (threeRegAlu .or b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_mulImm32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .mulImm32 a b x = some (threeRegAlu .mul32 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_setLtUImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .setLtUImm a b x = some (threeRegAlu .setLtU b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_setLtSImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .setLtSImm a b x = some (threeRegAlu .setLtS b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloLImm32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloLImm32 a b x = some (threeRegAlu .shloL32 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloRImm32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloRImm32 a b x = some (threeRegAlu .shloR32 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_sharRImm32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .sharRImm32 a b x = some (threeRegAlu .sharR32 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_negAddImm32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .negAddImm32 a b x = some (threeRegAlu .sub32 x b 0) := by
  simp only [twoRegImmAlu, threeRegAlu, Option.some.injEq]
  congr 1
  have : ((x : Int) + two32 - b) % (two32 : Int) = (((x + two32 - b % two32) % two32 : Nat) : Int) := by
    simp only [two32]; omega
  rw [this, Int.toNat_natCast]

theorem imm_setGtUImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .setGtUImm a b x = some (threeRegAlu .setLtU x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_setGtSImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .setGtSImm a b x = some (threeRegAlu .setLtS x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloLImmAlt32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloLImmAlt32 a b x = some (threeRegAlu .shloL32 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloRImmAlt32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloRImmAlt32 a b x = some (threeRegAlu .shloR32 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_sharRImmAlt32 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .sharRImmAlt32 a b x = some (threeRegAlu .sharR32 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_cmovIzImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .cmovIzImm a b x = some (threeRegAlu .cmovIz x b a) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_cmovNzImm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .cmovNzImm a b x = some (threeRegAlu .cmovNz x b a) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_addImm64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .addImm64 a b x = some (threeRegAlu .add64 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_mulImm64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .mulImm64 a b x = some (threeRegAlu .mul64 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloLImm64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloLImm64 a b x = some (threeRegAlu .shloL64 b x 0) := by
  simp only [twoRegImmAlu, threeRegAlu, Option.some.injEq]
  exact sext_of_ge _ _ le_rfl (Nat.mod_lt _ (by decide))

theorem imm_shloRImm64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloRImm64 a b x = some (threeRegAlu .shloR64 b x 0) := by
  simp only [twoRegImmAlu, threeRegAlu, Option.some.injEq]
  exact sext_of_ge _ _ le_rfl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb)

theorem imm_sharRImm64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .sharRImm64 a b x = some (threeRegAlu .sharR64 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_negAddImm64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .negAddImm64 a b x = some (threeRegAlu .sub64 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloLImmAlt64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloLImmAlt64 a b x = some (threeRegAlu .shloL64 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_shloRImmAlt64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .shloRImmAlt64 a b x = some (threeRegAlu .shloR64 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_sharRImmAlt64 (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .sharRImmAlt64 a b x = some (threeRegAlu .sharR64 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_rotR64Imm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .rotR64Imm a b x = some (threeRegAlu .rotR64 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_rotR64ImmAlt (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .rotR64ImmAlt a b x = some (threeRegAlu .rotR64 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_rotR32Imm (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .rotR32Imm a b x = some (threeRegAlu .rotR32 b x 0) := by
  simp [twoRegImmAlu, threeRegAlu]

theorem imm_rotR32ImmAlt (a b x : Nat) (hb : b < 2 ^ 64) (hx : x < 2 ^ 64) :
    twoRegImmAlu .rotR32ImmAlt a b x = some (threeRegAlu .rotR32 x b 0) := by
  simp [twoRegImmAlu, threeRegAlu]

/-- `twoRegImmAlu` is `none` on the loads and stores. -/
theorem imm_storeIndU8 (a b x : Nat) : twoRegImmAlu .storeIndU8 a b x = none := rfl
theorem imm_storeIndU16 (a b x : Nat) : twoRegImmAlu .storeIndU16 a b x = none := rfl
theorem imm_storeIndU32 (a b x : Nat) : twoRegImmAlu .storeIndU32 a b x = none := rfl
theorem imm_storeIndU64 (a b x : Nat) : twoRegImmAlu .storeIndU64 a b x = none := rfl
theorem imm_loadIndU8 (a b x : Nat) : twoRegImmAlu .loadIndU8 a b x = none := rfl
theorem imm_loadIndI8 (a b x : Nat) : twoRegImmAlu .loadIndI8 a b x = none := rfl
theorem imm_loadIndU16 (a b x : Nat) : twoRegImmAlu .loadIndU16 a b x = none := rfl
theorem imm_loadIndI16 (a b x : Nat) : twoRegImmAlu .loadIndI16 a b x = none := rfl
theorem imm_loadIndU32 (a b x : Nat) : twoRegImmAlu .loadIndU32 a b x = none := rfl
theorem imm_loadIndI32 (a b x : Nat) : twoRegImmAlu .loadIndI32 a b x = none := rfl
theorem imm_loadIndU64 (a b x : Nat) : twoRegImmAlu .loadIndU64 a b x = none := rfl

/-! ## §A.5.9: two registers -/

section rows2
variable (a : Nat)
theorem row_moveReg : twoRegAlu .moveReg a = a := rfl
theorem row_countSetBits64 : twoRegAlu .countSetBits64 a = popcount 64 a := rfl
theorem row_countSetBits32 : twoRegAlu .countSetBits32 a = popcount 32 (a % 2 ^ 32) := rfl
theorem row_leadingZeroBits64 : twoRegAlu .leadingZeroBits64 a = leadingZeros 64 a := rfl
theorem row_leadingZeroBits32 : twoRegAlu .leadingZeroBits32 a = leadingZeros 32 (a % 2 ^ 32) := rfl
theorem row_trailingZeroBits64 : twoRegAlu .trailingZeroBits64 a = trailingZeros 64 a := rfl
theorem row_trailingZeroBits32 : twoRegAlu .trailingZeroBits32 a = trailingZeros 32 (a % 2 ^ 32) := rfl
theorem row_signExtend8 : twoRegAlu .signExtend8 a = u64 (signed 1 (a % 2 ^ 8)) := rfl
theorem row_signExtend16 : twoRegAlu .signExtend16 a = u64 (signed 2 (a % 2 ^ 16)) := rfl
theorem row_zeroExtend16 : twoRegAlu .zeroExtend16 a = a % 2 ^ 16 := rfl
theorem row_reverseBytes : twoRegAlu .reverseBytes a = decodeLE (encodeLE 8 a).reverse := rfl
end rows2

/-- Bit `i` of `x`: $\lfloor x / 2^i \rfloor \bmod 2 = 1$. -/
theorem bit_eq (x i : Nat) : bit x i = decide (x / 2 ^ i % 2 = 1) := rfl

/-- Reducing modulo $2^m$ keeps the bits below `m`. -/
theorem bit_mod (x m i : Nat) (h : i < m) : bit (x % 2 ^ m) i = bit x i := by
  simp only [Num.bit_eq_testBit, Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]

/-- popcount over no bits is 0 … -/
theorem popcount_zero (x : Nat) : popcount 0 x = 0 := rfl

/-- … and one more bit adds that bit. -/
theorem popcount_succ (w x : Nat) :
    popcount (w + 1) x = popcount w x + (if bit x w then 1 else 0) := by
  simp only [popcount, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
  generalize (if bit x w then 1 else 0) = c
  induction (List.range w) generalizing c with
  | nil => simp
  | cons y l ih => simp only [List.foldr_cons]; rw [ih]; omega

theorem popcount_mod (w m x : Nat) (h : w ≤ m) : popcount w (x % 2 ^ m) = popcount w x := by
  induction w with
  | zero => rfl
  | succ w ih => rw [popcount_succ, popcount_succ, ih (by omega), bit_mod _ _ _ (by omega)]

/-- trailingZeros is the least `n ≤ w` with bit `n` set, or `w`. -/
theorem trailingZeros_eq (w x n : Nat) (hn : n ≤ w) (hbefore : ∀ j < n, bit x j = false)
    (hat : n = w ∨ bit x n = true) : trailingZeros w x = n := by
  unfold trailingZeros
  by_cases hw : n = w
  · subst hw
    suffices h : (List.range n).find? (fun i => bit x i) = none by simp [h]
    simpa [List.find?_eq_none] using hbefore
  · have hlt : n < w := by omega
    have hat' := hat.resolve_left hw
    suffices h : (List.range w).find? (fun i => bit x i) = some n by simp [h]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hat', n, by simpa using hlt, by simp, fun k hk => ?_⟩
    simpa using hbefore k (by simpa using hk)

/-- leadingZeros is the least `n ≤ w` with bit `w - 1 - n` set, or `w`. -/
theorem leadingZeros_eq (w x n : Nat) (hn : n ≤ w) (hbefore : ∀ j < n, bit x (w - 1 - j) = false)
    (hat : n = w ∨ bit x (w - 1 - n) = true) : leadingZeros w x = n := by
  unfold leadingZeros
  by_cases hw : n = w
  · subst hw
    suffices h : (List.range n).find? (fun i => bit x (n - 1 - i)) = none by simp [h]
    simpa [List.find?_eq_none] using hbefore
  · have hlt : n < w := by omega
    have hat' := hat.resolve_left hw
    suffices h : (List.range w).find? (fun i => bit x (w - 1 - i)) = some n by simp [h]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hat', n, by simpa using hlt, by simp, fun k hk => ?_⟩
    simpa using hbefore k (by simpa using hk)

theorem trailingZeros_mod (w m x : Nat) (h : w ≤ m) : trailingZeros w (x % 2 ^ m) = trailingZeros w x := by
  unfold trailingZeros
  congr 1
  apply List.find?_congr
  intro i hi; simp at hi; exact bit_mod _ _ _ (by omega)

theorem leadingZeros_mod (w m x : Nat) (h : w ≤ m) : leadingZeros w (x % 2 ^ m) = leadingZeros w x := by
  unfold leadingZeros
  congr 1
  apply List.find?_congr
  intro i hi; simp at hi; exact bit_mod _ _ _ (by omega)

/-- $\mathcal{Z}_n(a \bmod 2^{8n})$ is the balanced residue of `a` modulo $2^{8n}$ ($n = 1, 2$). -/
theorem s8_eq (a : Nat) : signed 1 (a % 2 ^ 8) = Int.bmod a (2 ^ 8) := by
  simp only [signed]; rw [Int.bmod_def]
  have := Nat.mod_lt a (show 0 < 2 ^ 8 by decide)
  have : (a : Int) % (2 ^ 8 : Nat) = ((a % 2 ^ 8 : Nat) : Int) := by push_cast; rfl
  push_cast at this ⊢; rw [this]; split <;> split <;> omega

theorem s16_eq (a : Nat) : signed 2 (a % 2 ^ 16) = Int.bmod a (2 ^ 16) := by
  simp only [signed]; rw [Int.bmod_def]
  have := Nat.mod_lt a (show 0 < 2 ^ 16 by decide)
  have : (a : Int) % (2 ^ 16 : Nat) = ((a % 2 ^ 16 : Nat) : Int) := by push_cast; rfl
  push_cast at this ⊢; rw [this]; split <;> split <;> omega

/-- Reversing the 8 octets: octet $k$ of `a` becomes octet $7 - k$. -/
theorem reverseBytes_eq (a : Nat) :
    decodeLE (encodeLE 8 a).reverse =
      a / 2 ^ 56 % 256 + a / 2 ^ 48 % 256 * 2 ^ 8 + a / 2 ^ 40 % 256 * 2 ^ 16 +
      a / 2 ^ 32 % 256 * 2 ^ 24 + a / 2 ^ 24 % 256 * 2 ^ 32 + a / 2 ^ 16 % 256 * 2 ^ 40 +
      a / 2 ^ 8 % 256 * 2 ^ 48 + a % 256 * 2 ^ 56 := by
  simp [encodeLE, decodeLE, Nat.div_div_eq_div_mul]
  omega

end Spec.Pvm
