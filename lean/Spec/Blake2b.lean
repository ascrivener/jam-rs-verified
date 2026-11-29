import JAM.Blake2b

/-! # Characterisations of jam-lean's Blake2b (GP §3.8)

The refinement proofs use jam-lean's $\mathcal{H}$ only through these lemmas (CLAUDE.md, "Spec
layer"). Most restate one jam-lean definition in a form a Rust loop can be matched against: the
`for` loop of `compress` as a fold of `roundWith`, `hash 32` with `blocks` inlined. Each is proved
once, by unfolding. -/

namespace Spec.Blake2b

open JAM.Blake2b

/-- $\mathcal{H}$ = Blake2b-256 outputs 32 octets, on every input. -/
theorem hash256_size (m : ByteArray) : (JAM.Blake2b.hash256 m).size = 32 := by
  simp [JAM.Blake2b.hash256, JAM.Blake2b.hash, ByteArray.size]

/-- The initialisation vector, entry by entry. -/
theorem iv_eq : iv = #v[
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179] := rfl

/-- The message schedule, row by row. -/
theorem sigma_eq : sigma = #v[
    #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #v[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    #v[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    #v[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    #v[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    #v[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    #v[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    #v[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    #v[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    #v[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]] := rfl

theorem rotr_eq (x n : UInt64) : rotr x n = (x >>> n) ||| (x <<< (64 - n)) := rfl

/-- $G$ as a chain of eight updates. -/
theorem mix_eq (v : Vector UInt64 16) (a b c d : Fin 16) (x y : UInt64) :
    mix v a b c d x y =
      let v := v.set a (v[a] + v[b] + x)
      let v := v.set d (rotr (v[d] ^^^ v[a]) 32)
      let v := v.set c (v[c] + v[d])
      let v := v.set b (rotr (v[b] ^^^ v[c]) 24)
      let v := v.set a (v[a] + v[b] + y)
      let v := v.set d (rotr (v[d] ^^^ v[a]) 16)
      let v := v.set c (v[c] + v[d])
      v.set b (rotr (v[b] ^^^ v[c]) 63) := rfl

/-- Word `i` of a block: the right fold over its eight octets that `words` computes. -/
theorem words_getElem (block : List UInt8) (i : Nat) (hi : i < 16) :
    (words block)[i] =
      (List.range 8).foldr (fun k (acc : UInt64) => (acc <<< 8) ||| (block.getD (8 * i + k) 0).toUInt64) 0 := by
  simp [words]

/-- The eight applications of $G$ in one round of `compress`, with σ row `s` (the body of
    `compress`'s `for` loop, named). -/
def roundWith (m : Vector UInt64 16) (s : Vector (Fin 16) 16) (v : Vector UInt64 16) :
    Vector UInt64 16 :=
  let v := mix v 0 4 8 12 m[s[0]] m[s[1]]
  let v := mix v 1 5 9 13 m[s[2]] m[s[3]]
  let v := mix v 2 6 10 14 m[s[4]] m[s[5]]
  let v := mix v 3 7 11 15 m[s[6]] m[s[7]]
  let v := mix v 0 5 10 15 m[s[8]] m[s[9]]
  let v := mix v 1 6 11 12 m[s[10]] m[s[11]]
  let v := mix v 2 7 8 13 m[s[12]] m[s[13]]
  mix v 3 4 9 14 m[s[14]] m[s[15]]

/-- Round `r` of `compress`: σ row `r mod 10`. -/
def roundAt (m : Vector UInt64 16) (v : Vector UInt64 16) (r : Nat) : Vector UInt64 16 :=
  roundWith m (sigma[r % 10]'(Nat.mod_lt _ (by decide))) v

/-- $F$ with its `for` loop as a fold over the twelve rounds. -/
theorem compress_eq (h : Vector UInt64 8) (block : List UInt8) (t : Nat) (last : Bool) :
    compress h block t last =
      let v0 := h ++ iv
      let v1 := v0.set 12 (v0[12] ^^^ UInt64.ofNat (t % 2 ^ 64))
      let v2 := v1.set 13 (v1[13] ^^^ UInt64.ofNat (t / 2 ^ 64))
      let v3 := if last then v2.set 14 (v2[14] ^^^ 0xFFFFFFFFFFFFFFFF) else v2
      let v := (List.range 12).foldl (roundAt (words block)) v3
      Vector.ofFn fun i => h[i] ^^^ v[i.val] ^^^ v[i.val + 8] := by
  simp only [compress, Id.run]
  cases last <;> simp [List.forIn_pure_yield_eq_foldl, List.range_eq_range'] <;> rfl

/-- $\mathcal{H}$ with `blocks` inlined: all blocks but the last (of at least one) compressed with
    the counter at their end, then the last with the message length and the final flag, then the
    first 32 octets of the state, little-endian. -/
theorem hash256_eq (msg : ByteArray) :
    JAM.Blake2b.hash256 msg =
      let h0 := iv.set 0 (iv[0] ^^^ 0x01010000 ^^^ UInt64.ofNat 32)
      let nb := max 1 ((msg.size + 127) / 128)
      let block (k : Nat) : List UInt8 := (msg.extract (128 * k) (128 * k + 128)).toList
      let h := (List.range (nb - 1)).foldl (fun h k => compress h (block k) (128 * (k + 1)) false) h0
      let h := compress h (block (nb - 1)) msg.size true
      ⟨((List.range 32).map fun k => ((h[k / 8]?.getD 0) >>> (8 * (k % 8)).toUInt64).toUInt8).toArray⟩ :=
  rfl

end Spec.Blake2b
