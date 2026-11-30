import Spec.Bls12381

/-! # Characterisation of jam-lean's BLS12-381 point encodings

`G1.decodeUncompressed`, `G1.encodeUncompressed`, `G1.compress`, `G1.decompress` and
`Pairing.G2.decode`, restated without `for` loops: a 48-octet big-endian coordinate is
`be48 bs off first` (its first octet given separately, so a flag mask can be applied), and
`Field.toBE` is the reverse of `leDigits`. -/

namespace Spec.Bls12381

open JamCrypto

/-- `Field.powMod` is $a^e \bmod m$. -/
theorem field_powMod_eq (a e m : Nat) : Field.powMod a e m = a ^ e % m := by
  have : Field.powMod a e m = Modular.powMod a e m := rfl
  rw [this, Spec.CryptoField.powMod_eq]

theorem ofBE_eq (bs : List UInt8) : Field.ofBE bs = bs.foldl (fun acc b => acc * 256 + b.toNat) 0 := rfl

/-- The `n` little-endian octets of `x mod 256^n`. -/
def leDigits : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x % 256) :: leDigits n (x / 256)

theorem toLE_loop (l : List Nat) (out : Array UInt8) (v : Nat) :
    l.foldl (fun (s : Array UInt8 × Nat) (_ : Nat) => (s.1.push (UInt8.ofNat (s.2 % 256)), s.2 / 256)) (out, v) =
      ((out.toList ++ leDigits l.length v).toArray, v / 256 ^ l.length) := by
  induction l generalizing out v with
  | nil => simp [leDigits]
  | cons _ l ih =>
    rw [List.foldl_cons, ih]
    simp only [Array.toList_push, List.append_assoc, List.singleton_append, List.length_cons, leDigits,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 256]

theorem toLE_eq (n x : Nat) : Field.toLE n x = leDigits n x := by
  unfold Field.toLE
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', forIn_yield_foldl]
  rw [pure_bind, toLE_loop]
  simp [Std.Legacy.Range.size]; rfl

theorem toBE_eq (n x : Nat) : Field.toBE n x = (leDigits n x).reverse := by
  unfold Field.toBE; rw [toLE_eq]

/-- A 48-octet big-endian number at `off`, with the first octet supplied as `first`. -/
def be48 (bs : ByteArray) (off : Nat) (first : UInt8) : Nat :=
  Field.ofBE (first :: (List.range' (off + 1) 47).map bs.get!)

theorem be_loop (bs : ByteArray) (off s n a : Nat) :
    (List.range' s n).foldl (fun v i => v * 256 + (bs.get! (off + i)).toNat) a =
      ((List.range' (off + s) n).map bs.get!).foldl (fun acc b => acc * 256 + b.toNat) a := by
  induction n generalizing s a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.range'_succ, List.foldl_cons, List.map_cons, List.foldl_cons, ih,
      Nat.add_assoc]

theorem be48_eq (bs : ByteArray) (off : Nat) (first : UInt8) :
    be48 bs off first = (List.range' 1 47).foldl (fun v i => v * 256 + (bs.get! (off + i)).toNat) first.toNat := by
  rw [be_loop, be48, ofBE_eq, List.foldl_cons, Nat.zero_mul, Nat.zero_add]

theorem be48_from_zero (bs : ByteArray) (off s : Nat) :
    (List.range' s 48).foldl (fun v j => v * 256 + (bs.get! (off + j)).toNat) 0 =
      be48 bs (off + s) (bs.get! (off + s)) := by
  rw [be48_eq, be_loop, be_loop, List.range'_succ, List.map_cons, List.foldl_cons, Nat.zero_mul,
    Nat.zero_add, Nat.add_assoc]

namespace G1

/-- `decodeUncompressed` without loops. -/
theorem decodeUncompressed_eq (bs : ByteArray) (off : Nat) : G1.decodeUncompressed bs off =
    if off + 96 > bs.size then none else
    if bs.get! off &&& 0x80 != 0 then none else
    if bs.get! off &&& 0x40 != 0 then
      (if be48 bs off (bs.get! off &&& 0x1f) == 0 && be48 bs (off + 48) (bs.get! (off + 48)) == 0
        then some ⟨0, 0, true⟩ else none)
    else if be48 bs off (bs.get! off &&& 0x1f) ≥ Fq.P || be48 bs (off + 48) (bs.get! (off + 48)) ≥ Fq.P then none
    else if G1.onCurve ⟨be48 bs off (bs.get! off &&& 0x1f), be48 bs (off + 48) (bs.get! (off + 48)), false⟩
      then some ⟨be48 bs off (bs.get! off &&& 0x1f), be48 bs (off + 48) (bs.get! (off + 48)), false⟩ else none := by
  unfold G1.decodeUncompressed
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', forIn_yield_foldl]
  have h1 : [1:48].size = 47 := rfl
  have h2 : [48:96].size = 48 := rfl
  rw [h1, h2, ← be48_eq, be48_from_zero]
  simp only [pure_bind]
  rfl

theorem encodeUncompressed_eq (p : G1.Aff) : G1.encodeUncompressed p =
    if p.inf then 0x40 :: List.replicate 95 0
    else (leDigits 48 p.x).reverse ++ (leDigits 48 p.y).reverse := by
  unfold G1.encodeUncompressed; simp only [toBE_eq]

theorem leDigits_length (n x : Nat) : (leDigits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [leDigits, ih]

theorem compress_eq (p : G1.Aff) : G1.compress p =
    if p.inf then 0xc0 :: List.replicate 47 0
    else ((leDigits 48 p.x).reverse.head! ||| (0x80 ||| (if p.y > (Fq.P - 1) / 2 then 0x20 else 0))) ::
      (leDigits 48 p.x).reverse.tail := by
  unfold G1.compress
  simp only [toBE_eq]
  split
  · rfl
  · generalize hd : (leDigits 48 p.x).reverse = d
    have hl : d.length = 48 := by rw [← hd, List.length_reverse, leDigits_length]
    match d, hl with
    | b :: rest, _ => rfl

theorem decompress_eq (bs : List UInt8) : G1.decompress bs =
    if bs.length != 48 then none
    else if bs.head! &&& 0x80 == 0 then none
    else
      let x := Field.ofBE ((bs.head! &&& 0x1f) :: bs.tail)
      if bs.head! &&& 0x40 != 0 then
        (if bs.head! &&& 0x20 != 0 || x != 0 then none else some ⟨0, 0, true⟩)
      else if x ≥ Fq.P then none
      else
        let y2 := Fq.add (Fq.mul (Fq.sq x) x) 4
        let y := y2 ^ ((Fq.P + 1) / 4) % Fq.P
        if Fq.sq y != y2 then none
        else
          let y := if (y > (Fq.P - 1) / 2) == (bs.head! &&& 0x20 != 0) then y else Fq.neg y
          if G1.inSubgroup ⟨x, y, false⟩ then some ⟨x, y, false⟩ else none := by
  unfold G1.decompress
  simp only [field_powMod_eq]
  rfl

end G1

theorem num_eq (bs : ByteArray) (off : Nat) (mask : Bool) :
    (List.range' 0 48).foldl (fun v i => v * 256 +
      (if (mask && i == 0) = true then bs.get! (off + i) &&& 0x1f else bs.get! (off + i)).toNat) 0 =
      be48 bs off (if mask then bs.get! off &&& 0x1f else bs.get! off) := by
  rw [List.range'_succ, List.foldl_cons, be48_eq]
  simp only [beq_self_eq_true, Bool.and_true, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  have : ((if mask = true then bs.get! off &&& 0x1f else bs.get! off).toNat) =
      (if mask then bs.get! off &&& 0x1f else bs.get! off).toNat := rfl
  rw [this]
  apply List.foldl_ext
  intro v i hi
  have : i ≠ 0 := by simp [List.mem_range'] at hi; omega
  simp [this]

namespace G2

/-- `G2.decode` without loops: coordinates `x.c1, x.c0, y.c1, y.c0` at offsets 0, 48, 96, 144. -/
theorem g2_decode_eq (bs : ByteArray) : Pairing.G2.decode bs =
    if bs.size != 192 then none else
    if bs.get! 0 &&& 0x80 != 0 then none else
    let x1 := be48 bs 0 (bs.get! 0 &&& 0x1f)
    let x0 := be48 bs 48 (bs.get! 48)
    let y1 := be48 bs 96 (bs.get! 96)
    let y0 := be48 bs 144 (bs.get! 144)
    if bs.get! 0 &&& 0x40 != 0 then
      (if x0 == 0 && x1 == 0 && y0 == 0 && y1 == 0 then some ⟨JamCrypto.Pairing.Fq2.zero, JamCrypto.Pairing.Fq2.zero, true⟩ else none)
    else if x0 ≥ Fq.P || x1 ≥ Fq.P || y0 ≥ Fq.P || y1 ≥ Fq.P then none
    else if (JamCrypto.Pairing.Fq2.mk y0 y1).sq == ((JamCrypto.Pairing.Fq2.mk x0 x1).sq.mul (JamCrypto.Pairing.Fq2.mk x0 x1)).add (JamCrypto.Pairing.Fq2.mulXi ⟨4, 0⟩)
      then some ⟨⟨x0, x1⟩, ⟨y0, y1⟩, false⟩ else none := by
  unfold Pairing.G2.decode
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', forIn_yield_foldl]
  have h1 : [:48].size = 48 := rfl
  simp only [h1, bind_pure, num_eq, Bool.false_eq_true, ↓reduceIte]
  rfl

end G2

end Spec.Bls12381
