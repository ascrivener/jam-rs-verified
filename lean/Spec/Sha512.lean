import JAM.Sha512
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-! # Characterisation of jam-lean's SHA-512 (`JAM.Sha512.hash`)

`hash_length` gives the output length, for the model witness of `Bridge.Sha512Refines`. The rest
restates jam-lean's definitions for the proof that the Rust `jam_hash::sha512` is jam-lean's hash
(CLAUDE.md, "Spec layer"): `compress_eq` (the schedule and the 80 rounds as folds, `compressB`) and
`hash_eq` (the padded message `padded` and the block loop as a fold), each proved once by
unfolding. -/

namespace Spec.Sha512

open JAM.Sha512

theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, h, ih, Nat.mul_succ, Nat.add_comm]

/-- SHA-512 digests are 64 octets. -/
theorem hash_length (msg : List UInt8) : (JAM.Sha512.hash msg).length = 64 := by
  unfold JAM.Sha512.hash
  simp only [Id.run]
  generalize (forIn' (m := Id) (ρ := Std.Legacy.Range) (α := Nat) _ _ _ : Id (Vector UInt64 8)) = h
  show (List.flatMap _ (Vector.toList h)).length = 64
  rw [flatMap_length_const _ _ 8 (by intro x; simp)]
  simp

/-- The round constants, entry by entry. -/
theorem K_eq : K = #v[
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538,
    0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe,
    0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235,
    0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab,
    0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
    0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218,
    0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8, 0x1e376c085141ab53,
    0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c,
    0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
    0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817] := rfl

/-- The initial hash value, entry by entry. -/
theorem H0_eq : H0 = #v[
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179] := rfl

/-- Reading a vector with a proof is reading it with `!`. -/
theorem vget {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) : v[i] = v[i]! :=
  (getElem!_pos v i h).symm
/-- Setting in bounds is `setIfInBounds`. -/
theorem vset {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (x : α) (h : i < n) :
    v.set i x h = v.setIfInBounds i x := by
  apply Vector.ext; intro j hj; rw [Vector.getElem_set, Vector.getElem_setIfInBounds hj]
/-- Reading a `ByteArray` with a proof is reading it with `!`. -/
theorem bget (m : ByteArray) (i : Nat) (h : i < m.size) : m[i] = m[i]! := (getElem!_pos m i h).symm

/-- Schedule word `t < 16` of the block at `off`: its eight octets, big-endian. -/
def wordAt (m : ByteArray) (off t : Nat) : UInt64 :=
  (List.range' 0 8).foldl (fun b j => b <<< 8 ||| m[off + 8 * t + j]!.toUInt64) 0

/-- The message schedule $W_0 \ldots W_{79}$. -/
def sched (m : ByteArray) (off : Nat) : Vector UInt64 80 :=
  (List.range' 16 64).foldl (fun b x => b.setIfInBounds x
      (b[x - 16]! + (rotr b[x - 15]! 1 ^^^ rotr b[x - 15]! 8 ^^^ b[x - 15]! >>> 7) + b[x - 7]! +
        (rotr b[x - 2]! 19 ^^^ rotr b[x - 2]! 61 ^^^ b[x - 2]! >>> 6)))
    ((List.range' 0 16).foldl (fun b x => b.setIfInBounds x (wordAt m off x)) (Vector.replicate 80 0))

/-- The working variables $a, \ldots, h$. -/
abbrev S8 := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- One of the 80 rounds. -/
def roundT (w : Vector UInt64 80) (b : S8) (x : Nat) : S8 :=
  let t1 := b.2.2.2.2.2.2.2 + (rotr b.2.2.2.2.1 14 ^^^ rotr b.2.2.2.2.1 18 ^^^ rotr b.2.2.2.2.1 41) +
    (b.2.2.2.2.1 &&& b.2.2.2.2.2.1 ^^^ ~~~b.2.2.2.2.1 &&& b.2.2.2.2.2.2.1) + K[x]! + w[x]!
  let t2 := (rotr b.1 28 ^^^ rotr b.1 34 ^^^ rotr b.1 39) + (b.1 &&& b.2.1 ^^^ b.1 &&& b.2.2.1 ^^^ b.2.1 &&& b.2.2.1)
  (t1 + t2, b.1, b.2.1, b.2.2.1, b.2.2.2.1 + t1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1)

/-- `compress` with its loops as folds. -/
def compressB (h : Vector UInt64 8) (m : ByteArray) (off : Nat) : Vector UInt64 8 :=
  let s := (List.range' 0 80).foldl (fun b x => roundT (sched m off) b x) (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!)
  #v[h[0]! + s.1, h[1]! + s.2.1, h[2]! + s.2.2.1, h[3]! + s.2.2.2.1, h[4]! + s.2.2.2.2.1,
    h[5]! + s.2.2.2.2.2.1, h[6]! + s.2.2.2.2.2.2.1, h[7]! + s.2.2.2.2.2.2.2]

/-- `compress` with its loops as folds and its reads with `!` (the indices are in bounds). -/
theorem compress_eq (h : Vector UInt64 8) (m : ByteArray) (off : Nat) (hoff : off + 128 ≤ m.size) :
    compress h m off hoff = compressB h m off := by
  unfold compress
  simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Std.Legacy.Range.size, vget, vset, bget, List.foldl_subtype, List.unattach_attach,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [compressB, roundT, sched, wordAt, pure]

/-- jam-lean's padded message (FIPS 180-4 §5.1.2). -/
def padded (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate ((128 - (msg.length + 17) % 128) % 128) 0 ++
    (List.range 16).map fun i => UInt8.ofNat ((8 * msg.length) / 2 ^ (8 * (15 - i)) % 256)

/-- SHA-512 with its block loop as a fold. -/
theorem hash_eq (msg : List UInt8) :
    JAM.Sha512.hash msg =
      let mb : ByteArray := ⟨(padded msg).toArray⟩
      let h := (List.range' 0 (mb.size / 128)).foldl (fun h i => compressB h mb (128 * i)) H0
      h.toList.flatMap fun x => (List.range 8).map fun j => (x >>> (8 * (7 - j)).toUInt64).toUInt8 := by
  unfold JAM.Sha512.hash
  simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Std.Legacy.Range.size, compress_eq, List.foldl_subtype, List.unattach_attach, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- The padded message is one or two blocks longer than the message's full blocks. -/
theorem padded_length (l : List UInt8) :
    (padded l).length = 128 * (l.length / 128 + (if l.length % 128 + 17 ≤ 128 then 1 else 2)) := by
  simp only [padded, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    List.length_map, List.length_range]
  split <;> omega

/-- Byte `j < 16` of the 128-bit big-endian length field of `padded`. -/
theorem lenByte_hi (n j : Nat) (hj : j < 8) :
    (8 * n) / 2 ^ (8 * (15 - j)) % 256 = (n / 2 ^ 61) / 2 ^ (8 * (7 - j)) % 256 := by
  have h1 : 2 ^ (8 * (15 - j)) = 2 ^ 64 * 2 ^ (8 * (7 - j)) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, ← Nat.div_div_eq_div_mul]
  congr 2
  rw [show (2:Nat) ^ 64 = 8 * 2 ^ 61 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)]

theorem lenByte_lo (n j : Nat) (hj : 8 ≤ j) (hj' : j < 16) :
    (8 * n) / 2 ^ (8 * (15 - j)) % 256 = ((8 * n) % 2 ^ 64) / 2 ^ (8 * (15 - j)) % 256 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self ((8 * n) % 2 ^ 64)]
  congr 1
  rw [Nat.mod_mod_of_dvd]
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_add]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- The octets of `padded l`: the message, `0x80`, zeros, then the length field. -/
theorem padded_getD (l : List UInt8) (i : Nat) :
    (padded l).getD i 0 =
      if i < l.length then l.getD i 0
      else if i = l.length then 0x80
      else if i < (padded l).length - 16 then 0
      else if i < (padded l).length then
        UInt8.ofNat ((8 * l.length) / 2 ^ (8 * (15 - (i - ((padded l).length - 16)))) % 256)
      else 0 := by
  have hlen := padded_length l
  simp only [padded] at hlen ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, List.length_map, List.length_range]
  split_ifs <;> simp_all [List.getElem?_replicate] <;> first | omega | skip
  all_goals first
    | (split <;> rfl)
    | (rw [List.getElem?_range (by omega)]; rfl)
    | (rw [List.getElem?_eq_none (by simp; omega)]; rfl)

end Spec.Sha512
