import Generated.JamCodec.Funs
import Bridge.Bytes
import Bridge.JamCodec
import Spec.Sets
import Spec.JamCodec

/-! # The Rust codec refines jam-lean's (GP v0.8.1 Appendix C)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamCodec.lean`.

Each theorem states that a function of `crates/jam-codec`, as translated by Aeneas, terminates
without panicking and appends exactly jam-lean's encoding to its output vector. The hypotheses on
`out`'s length only rule out the vector growing past `usize::MAX`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCodec

open jam_codec Bridge

/-- The length of the output after an append. -/
theorem bytes_length_of {out out' : alloc.vec.Vec U8} {l : List UInt8}
    (h : bytes out' = bytes out ++ l) : out'.val.length = out.val.length + l.length := by
  have := congrArg List.length h
  simpa [bytes_def] using this

/-- Loop of `encode_fixed`: from counter `i` and remaining value `v`, the loop appends
    $\mathcal{E}_{l-i}(v)$. -/
theorem encode_fixed_loop_spec (l : Usize) (out : alloc.vec.Vec U8) (v : U64) (i : Usize)
    (hlen : out.val.length + (l.val - i.val) ≤ Usize.max) :
    encode_fixed_loop l out v i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.fixed (l.val - i.val) v.val ⦄ := by
  unfold encode_fixed_loop
  split
  · step*
    case hlen => simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    have hn : l.val - i.val = (l.val - i3.val) + 1 := by scalar_tac
    have hi2 : i2.val = v.val % 256 := by
      rw [i2_post, UScalar.cast_val_eq, i1_post, UScalar.val_and]
      simp [Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    have hv1 : v1.val = v.val / 256 := by rw [v1_post, Nat.shiftRight_eq_div_pow]
    rw [‹bytes _ = bytes out1 ++ _›, hn, hv1]
    simp [out1_post, Spec.Codec.fixed_succ, hi2]
  · simp_all [show l.val - i.val = 0 by scalar_tac, Spec.Codec.fixed_zero]
termination_by l.val - i.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}_l$: the Rust `encode_fixed l x out` appends exactly `JAM.Codec.fixed l x` to `out`.
    (`x < 2^64` by its type; jam-lean's `fixed` is defined on all of `Nat`.) -/
@[step]
theorem encode_fixed_spec (l : Usize) (x : U64) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + l.val ≤ Usize.max) :
    encode_fixed l x out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.fixed l.val x.val ⦄ := by
  unfold encode_fixed
  have := encode_fixed_loop_spec l out x 0#usize (by simpa using hlen)
  simpa using this

/-- The band search of `encode_nat`: from `l` (with every band below `l` already ruled out), the loop
    returns the `l' ≤ 8` with $2^{7l'} \le x$ (or `l' = 0`) and, when `l' < 8`, $x < 2^{7(l'+1)}$. -/
@[step]
theorem encode_nat_loop_spec (x : U64) (l : Usize) (hl : l.val ≤ 8)
    (hlo : l.val = 0 ∨ 2 ^ (7 * l.val) ≤ x.val) :
    encode_nat_loop x l ⦃ l' =>
      l'.val ≤ 8 ∧ (l'.val = 0 ∨ 2 ^ (7 * l'.val) ≤ x.val) ∧
      (l'.val < 8 → x.val < 2 ^ (7 * (l'.val + 1))) ⦄ := by
  unfold encode_nat_loop
  split
  · step*
    all_goals
      have hpow : (2 : Nat) ^ (7 * (l.val + 1)) < U64.size := by
        rw [U64.size, U64.numBits]
        exact Nat.pow_lt_pow_right (by decide) (by scalar_tac)
      have hi2 : i2.val = 2 ^ (7 * (l.val + 1)) := by
        rw [i2_post, i1_post, i_post, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
      first
      | (have : i2.val ≤ x.val := by scalar_tac
         right; rw [i_post]; omega)
      | (have : x.val < i2.val := by scalar_tac
         exact ⟨hl, hlo, fun _ => by omega⟩)
  · simp_all
termination_by 8 - l.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}$, assuming only that the encoding fits: the Rust `encode_nat x out` appends exactly
    `JAM.Codec.nat x` to `out`. -/
theorem encode_nat_spec_fit (x : U64) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.nat x.val).length ≤ Usize.max) :
    encode_nat x out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.nat x.val ⦄ := by
  unfold encode_nat
  step with encode_nat_loop_spec as ⟨l, hl8', hlo, hhi⟩
  split
  · -- l = 8: x ≥ 2^56, and ℰ(x) = [255] ⌢ ℰ_8(x).
    have hl : l.val = 8 := by scalar_tac
    have hx : 2 ^ 56 ≤ x.val := by
      rcases hlo with h | h
      · simp_all
      · simpa [hl] using h
    have hlen' : out.val.length + 9 ≤ Usize.max := by
      have := hlen; rw [Spec.Codec.nat_of_ge _ hx] at this
      simpa [Spec.Codec.length_fixed] using this
    step*
    · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    · rw [‹bytes _ = bytes out1 ++ _›, Spec.Codec.nat_of_ge _ hx]
      simp [out1_post]
  · -- l < 8: prefix octet, then ℰ_l(x mod 2^{8l}).
    have hl : l.val < 8 := by scalar_tac
    have hx := hhi hl
    have hlen' : out.val.length + 1 + l.val ≤ Usize.max := by
      have := hlen; rw [Spec.Codec.nat_of_lt _ _ hl hlo hx] at this
      simp [Spec.Codec.length_fixed] at this; omega
    have hpow : (2 : Nat) ^ (8 * l.val) < U64.size := by
      rw [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by decide) (by scalar_tac)
    have hi5 : ∀ (i2 : Usize) (i5 : U64), i2.val = 8 * l.val → i5.val = 1 <<< i2.val % U64.size →
        i5.val = 2 ^ (8 * l.val) := by
      intro i2 i5 h2 h5; rw [h5, h2, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
    step*
    · simp [i_post, Nat.shiftRight_le]
    · have : i3.val ≤ x.val := by rw [i3_post]; exact Nat.shiftRight_le _ _
      have : x.val < 2 ^ 56 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      scalar_tac
    · have := hi5 i2 i5 i2_post i5_post
      have : 1 ≤ 2 ^ (8 * l.val) := Nat.one_le_two_pow
      scalar_tac
    · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    · have h5 := hi5 i2 i5 i2_post i5_post
      have hi : i.val = 2 ^ (8 - l.val) := by
        rw [i_post, Nat.shiftRight_eq_div_pow, show (256 : Nat) = 2 ^ 8 from rfl,
          Nat.pow_div (by omega) (by decide)]
      have hi3 : i3.val = x.val / 2 ^ (8 * l.val) := by rw [i3_post, i2_post, Nat.shiftRight_eq_div_pow]
      have hi7 : i7.val = x.val % 2 ^ (8 * l.val) := by
        rw [i7_post, UScalar.val_and, i6_post, h5, Nat.and_two_pow_sub_one_eq_mod]
      have hi4 : i4.val = «prefix».val % 256 := by rw [i4_post, UScalar.cast_val_eq]; rfl
      rw [‹bytes _ = bytes out1 ++ _›, Spec.Codec.nat_of_lt _ _ hl hlo hx, hi7]
      simp only [bytes_def, out1_post, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append, hi4, prefix_post, i1_post, hi, hi3]
      rw [show (256 : Nat) = 2 ^ 8 from rfl, UInt8.ofNat_mod_size]

/-- $\mathcal{E}$: the Rust `encode_nat x out` appends exactly `JAM.Codec.nat x` to `out`. -/
@[step]
theorem encode_nat_spec (x : U64) (out : alloc.vec.Vec U8) (hlen : out.val.length + 9 ≤ Usize.max) :
    encode_nat x out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.nat x.val ⦄ :=
  encode_nat_spec_fit x out (by have := Spec.Codec.length_nat_le x.val; omega)

/-- A slice is shorter than $2^{64}$, so `len as u64` is exact. -/
theorem slice_len_lt {α : Type} (b : Slice α) : b.val.length < 2 ^ 64 := by
  have : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  have : b.val.length ≤ Usize.max := by scalar_tac
  have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  omega

/-- $\mathcal{E}(\updownarrow b)$, assuming only that the encoding fits: the Rust `encode_var b out` appends
    exactly `JAM.Codec.var b` to `out`, with the slice `b` read as a `ByteArray` (`Bridge.blob`). -/
theorem encode_var_spec_fit (b : Slice U8) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.var (blob b)).length ≤ Usize.max) :
    encode_var b out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.var (blob b) ⦄ := by
  unfold encode_var
  rw [Spec.Codec.var_eq, blob_toList, blob_size] at hlen ⊢
  simp only [List.length_append, sbytes_def, List.length_map] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = b.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using slice_len_lt b)
  have h1 := encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  have hl1 := congrArg List.length h1post
  simp only [bytes_def, List.length_map, List.length_append] at hl1
  rw [hi1] at hl1 h1post
  step*
  simp only [bytes_def] at h1post ⊢
  simp [out'_post, h1post]

/-- $\mathcal{E}(\updownarrow b)$: the Rust `encode_var b out` appends exactly `JAM.Codec.var b` to `out`, with
    the slice `b` read as a `ByteArray` (`Bridge.blob`). -/
@[step]
theorem encode_var_spec (b : Slice U8) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 9 + b.val.length ≤ Usize.max) :
    encode_var b out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.var (blob b) ⦄ :=
  encode_var_spec_fit b out (by
    rw [Spec.Codec.var_eq, blob_toList, blob_size]
    have := Spec.Codec.length_nat_le b.val.length
    simp; omega)

/-- An `Encode` instance refines the element encoder `e` if each call appends `e t`. -/
def EncodeRefines {T : Type} (inst : Encode T) (e : T → List UInt8) : Prop :=
  ∀ (t : T) (out : alloc.vec.Vec U8), out.val.length + (e t).length ≤ Usize.max →
    inst.encode t out ⦃ out' => bytes out' = bytes out ++ e t ⦄

/-- Loop of `encode_seq`: from index `i`, appends $\mathcal{E}$ of the rest of the sequence. -/
theorem encode_seq_loop_spec {T : Type} (inst : Encode T) (e : T → List UInt8)
    (he : EncodeRefines inst e) (xs : Slice T) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq e (xs.val.drop i.val)).length ≤ Usize.max) :
    encode_seq_loop inst xs out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq e (xs.val.drop i.val) ⦄ := by
  unfold encode_seq_loop
  dsimp only
  split
  · have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd, Spec.Codec.seq_cons] at hlen ⊢
    step*
    subst t_post
    have hlen1 : out.val.length + (e xs.val[i.val]).length ≤ Usize.max := by
      simp only [List.length_append] at hlen; omega
    have he1 := he _ out hlen1
    step with he1 as ⟨out1, h1⟩
    step*
    have := congrArg List.length h1
    simp only [bytes_def, List.length_map, List.length_append] at this hlen ⊢
    rw [i2_post]; omega
  · have : xs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}([x_0, x_1, \dots])$: if the `Encode` instance refines `e`, `encode_seq xs out` appends
    exactly `JAM.Codec.seq e xs`. -/
theorem encode_seq_spec {T : Type} (inst : Encode T) (e : T → List UInt8)
    (he : EncodeRefines inst e) (xs : Slice T) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.seq e xs.val).length ≤ Usize.max) :
    encode_seq inst xs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.seq e xs.val ⦄ := by
  have := encode_seq_loop_spec inst e he xs out 0#usize (by simpa using hlen)
  simpa using this

/-- $\mathcal{E}(\updownarrow[x_0, x_1, \dots])$: if the `Encode` instance refines `e`,
    `encode_var_seq xs out` appends exactly `JAM.Codec.varSeq e xs`. -/
theorem encode_var_seq_spec {T : Type} (inst : Encode T) (e : T → List UInt8)
    (he : EncodeRefines inst e) (xs : Slice T) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 9 + (JAM.Codec.seq e xs.val).length ≤ Usize.max) :
    encode_var_seq inst xs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.varSeq e xs.val ⦄ := by
  unfold encode_var_seq
  step*
  have hi1 : i1.val = xs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    apply Nat.mod_eq_of_lt
    have : Usize.max ≤ U64.max := by
      rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
    have h1 : xs.val.length ≤ Usize.max := by scalar_tac
    have h3 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    show xs.val.length < 2 ^ 64
    omega
  have hl1 := congrArg List.length out1_post
  have := Spec.Codec.length_nat_le i1.val
  simp only [bytes_def, List.length_map, List.length_append] at hl1
  have h2 := encode_seq_spec inst e he xs out1 (by omega)
  step with h2 as ⟨out2, h2post⟩
  rw [h2post, out1_post, hi1, Spec.Codec.varSeq_eq, List.append_assoc]

/-- $\mathcal{E}(\updownarrow[x_0, x_1, \dots])$, assuming only that the encoding fits: if the `Encode`
    instance refines `e`, `encode_var_seq xs out` appends exactly `JAM.Codec.varSeq e xs`. -/
theorem encode_var_seq_spec_fit {T : Type} (inst : Encode T) (e : T → List UInt8)
    (he : EncodeRefines inst e) (xs : Slice T) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq e xs.val).length ≤ Usize.max) :
    encode_var_seq inst xs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.varSeq e xs.val ⦄ := by
  unfold encode_var_seq
  rw [Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = xs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using slice_len_lt xs)
  have h1 := encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  rw [hi1] at h1post
  have hl1 := bytes_length_of h1post
  have h2 := encode_seq_spec inst e he xs out1 (by omega)
  step with h2 as ⟨out2, h2post⟩
  rw [h2post, h1post, List.append_assoc]

/-- The `u32` instance of `Encode` refines $\mathcal{E}_4$. -/
theorem u32_encode_refines :
    EncodeRefines U32.Insts.Jam_codecEncode (fun x => JAM.Codec.fixed 4 x.val) := by
  intro t out hlen
  simp only [U32.Insts.Jam_codecEncode.encode]
  step*
  simpa [Spec.Codec.length_fixed] using hlen

/-! ## The decoder -/

/-- `leading_ones b` is jam-lean's `leadingOnes` of the octet. Loop: bits 7, …, 8 - l are set. -/
theorem leading_ones_loop_spec (b : U8) (l : Usize) (hl : l.val ≤ 8)
    (hset : ∀ i < l.val, PVM.Num.bit b.val (7 - i) = true) :
    leading_ones_loop b l ⦃ l' => PVM.Blob.leadingOnes (UInt8.ofNat b.val) = l'.val ⦄ := by
  unfold leading_ones_loop
  split
  · have hb : (UInt8.ofNat b.val).toNat = b.val := by
      simp
    step*
    all_goals
      have hi2 : i2.val = b.val / 2 ^ (7 - l.val) % 2 := by
        rw [i2_post, UScalar.val_and, i1_post, i_post, Nat.shiftRight_eq_div_pow]
        simp [Nat.and_one_is_mod]
    · intro j hj
      rw [l1_post] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hset j hj
      · have : i2.val = 1 := by simp_all
        simp [Spec.Codec.bit_eq]; omega
    · rw [Spec.Codec.leadingOnes_eq _ l.val hl (by rwa [hb]) (fun _ => ?_)]
      have : i2.val ≠ 1 := fun h => by simp_all [UScalar.eq_equiv]
      rw [hb]; simp [Spec.Codec.bit_eq]; omega
  · have hb : (UInt8.ofNat b.val).toNat = b.val := by
      simp
    rw [Spec.Codec.leadingOnes_eq _ l.val hl (by rwa [hb]) (fun h => by scalar_tac)]
    simp
termination_by 8 - l.val
decreasing_by scalar_decr_tac

@[step]
theorem leading_ones_spec (b : U8) :
    leading_ones b ⦃ l => PVM.Blob.leadingOnes (UInt8.ofNat b.val) = l.val ⦄ :=
  leading_ones_loop_spec b 0#usize (by simp) (by simp)

/-- Loop of `decode_le`: counting `i` down to 0, `x` is $\mathcal{E}^{-1}$ of `bs[pos + i .. pos + n)`. -/
theorem decode_le_loop_spec (bs : Slice U8) (pos : Usize) (x : U64) (i : Usize) (n : Nat)
    (hin : i.val ≤ n) (hn : n ≤ 8) (hbound : pos.val + n ≤ bs.val.length)
    (hx : x.val = PVM.Num.decodeLE (((sbytes bs).drop (pos.val + i.val)).take (n - i.val))) :
    decode_le_loop bs pos x i ⦃ r =>
      r.val = PVM.Num.decodeLE (((sbytes bs).drop pos.val).take n) ⦄ := by
  unfold decode_le_loop
  split
  · have hlt := Spec.Codec.decodeLE_lt (((sbytes bs).drop (pos.val + i.val)).take (n - i.val))
    have hlen : (((sbytes bs).drop (pos.val + i.val)).take (n - i.val)).length = n - i.val := by
      simp; omega
    rw [hlen] at hlt
    have hpow : (256 : Nat) ^ (n - i.val) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by scalar_tac)
    step*
    have hi3 : i3.val < (sbytes bs).length := by simp; scalar_tac
    have hd : (sbytes bs).drop (pos.val + i1.val) =
        (sbytes bs)[pos.val + i1.val] :: (sbytes bs).drop (pos.val + i.val) := by
      rw [List.drop_eq_getElem_cons (by rw [← i3_post]; exact hi3)]
      congr 2; omega
    have hk : n - i1.val = (n - i.val) + 1 := by omega
    have hb : ((sbytes bs)[pos.val + i1.val]).toNat = i4.val := by
      simp [sbytes, i4_post, i3_post]
    rw [hd, hk, List.take_succ_cons, Spec.Codec.decodeLE_cons, hb, ← hx, x1_post, i2_post, i5_post,
      UScalar.cast_val_eq]
    have : i4.val < 2 ^ UScalarTy.U64.numBits := by simp [UScalarTy.numBits]; scalar_tac
    rw [Nat.mod_eq_of_lt this]; ring
  · have : i.val = 0 := by scalar_tac
    simp_all
termination_by i.val
decreasing_by scalar_decr_tac

/-- `decode_le bs pos n` is $\mathcal{E}^{-1}$ of `bs[pos .. pos + n)`, for `n ≤ 8`. -/
@[step]
theorem decode_le_spec (bs : Slice U8) (pos n : Usize) (hn : n.val ≤ 8)
    (hbound : pos.val + n.val ≤ bs.val.length) :
    decode_le bs pos n ⦃ r => r.val = PVM.Num.decodeLE (((sbytes bs).drop pos.val).take n.val) ⦄ :=
  decode_le_loop_spec bs pos 0#u64 n n.val le_rfl hn hbound (by simp [Spec.Codec.decodeLE_nil])

/-- Loop of `eq_at`: the result says whether `a[j] = bs[pos + j]` for every `j ≥ i`. -/
theorem eq_at_loop_spec (a bs : Slice U8) (pos i : Usize)
    (hbound : pos.val + a.val.length ≤ bs.val.length) :
    eq_at_loop a bs pos i ⦃ r =>
      (r = true ↔ ∀ j, i.val ≤ j → j < a.val.length → a.val[j]? = bs.val[pos.val + j]?) ⦄ := by
  unfold eq_at_loop
  dsimp only
  split
  · step*
    · -- a[i] ≠ bs[pos + i]: the comparison fails at j = i.
      have hne : i2 ≠ i4 := by simpa using ‹(i2 != i4) = true›
      simp only [Bool.false_eq_true, false_iff, not_forall]
      refine ⟨i.val, le_rfl, by scalar_tac, ?_⟩
      rw [List.getElem?_eq_getElem (by scalar_tac), List.getElem?_eq_getElem (by scalar_tac)]
      simp only [Option.some.injEq]
      simpa [i2_post, i4_post, i3_post] using hne
    · have heq : i2 = i4 := by
        by_contra h; exact ‹¬(i2 != i4) = true› (by simp [bne_iff_ne, h])
      rw [‹r = true ↔ _›, i5_post]
      constructor
      · intro h j hj hj'
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact h j hj hj'
        · rw [List.getElem?_eq_getElem (by scalar_tac), List.getElem?_eq_getElem (by scalar_tac)]
          simp only [Option.some.injEq]
          simpa [i2_post, i4_post, i3_post] using heq
      · intro h j hj hj'; exact h j (by omega) hj'
  · have : a.val.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok, true_iff]
    intro j hj hj'; omega
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem eq_at_spec (a bs : Slice U8) (pos : Usize) (hbound : pos.val + a.val.length ≤ bs.val.length) :
    eq_at a bs pos ⦃ r => (r = true ↔ ∀ j, j < a.val.length → a.val[j]? = bs.val[pos.val + j]?) ⦄ := by
  have := eq_at_loop_spec a bs pos 0#usize hbound
  simpa using this

/-- `nat_value`: the value given by the first octet `b` (with `l` leading ones) and the octets after it,
    as in jam-lean's `decodeNat?`. -/
@[step]
theorem nat_value_spec (bs : Slice U8) (pos : Usize) (b : U8) (l : Usize)
    (hl : PVM.Blob.leadingOnes (UInt8.ofNat b.val) = l.val)
    (hbound : pos.val + 1 + (if l.val = 8 then 8 else l.val) ≤ bs.val.length) :
    nat_value bs pos b l ⦃ x => x.val =
      if l.val = 8 then PVM.Num.decodeLE (((sbytes bs).drop (pos.val + 1)).take 8)
      else (b.val - (2 ^ 8 - 2 ^ (8 - l.val))) * 2 ^ (8 * l.val) +
        PVM.Num.decodeLE (((sbytes bs).drop (pos.val + 1)).take l.val) ⦄ := by
  unfold nat_value
  have hl8 : l.val ≤ 8 := hl ▸ Spec.Codec.leadingOnes_le _
  by_cases h8 : l = 8#usize
  · have hv : l.val = 8 := by simp [h8]
    simp only [h8] at hbound ⊢
    step*
  · have hv : l.val ≠ 8 := fun h => h8 (by scalar_tac)
    have hlt : l.val < 8 := by omega
    simp only [h8, ite_false, hv] at hbound ⊢
    have hbn : (UInt8.ofNat b.val).toNat = b.val := by simp
    have hbounds := Spec.Codec.leadingOnes_bounds (UInt8.ofNat b.val) (by omega)
    rw [hl, hbn, show (2 : Nat) ^ 8 = 256 from rfl] at hbounds
    have h87 : 2 ^ (8 - l.val) = 2 * 2 ^ (7 - l.val) := by
      rw [show 8 - l.val = (7 - l.val) + 1 by omega, Nat.pow_succ]; ring
    have hmul : 2 ^ (7 - l.val) * 2 ^ (8 * l.val) ≤ 2 ^ 56 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpow8 : 2 ^ (8 * l.val) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowU : (2 : Nat) ^ (8 * l.val) < U64.size := by
      rw [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by decide) (by scalar_tac)
    have hi1 : ∀ i1 : U64, i1.val = 256 >>> l.val → i1.val = 2 ^ (8 - l.val) := by
      intro i1 h; rw [h, Nat.shiftRight_eq_div_pow, show (256 : Nat) = 2 ^ 8 from rfl,
        Nat.pow_div (by omega) (by decide)]
    have hi5 : ∀ (i4 : Usize) (i5 : U64), i4.val = 8 * l.val → i5.val = 1 <<< i4.val % U64.size →
        i5.val = 2 ^ (8 * l.val) := by
      intro i4 i5 h4 h5; rw [h5, h4, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpowU]
    have hcast : ∀ i : U64, i = UScalar.cast UScalarTy.U64 b → i.val = b.val := by
      intro i h; rw [h, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
    have h7 : 2 ^ (7 - l.val) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    have h8 := Spec.Codec.decodeLE_lt (((sbytes bs).drop (pos.val + 1)).take l.val)
    have hlen8 : (((sbytes bs).drop (pos.val + 1)).take l.val).length = l.val := by simp; omega
    rw [hlen8, show (256 : Nat) ^ l.val = 2 ^ (8 * l.val) by rw [Nat.pow_mul]] at h8
    step*
    all_goals
      have := hi1 i1 i1_post
      have := hcast i i_post
      first
      | (simp; omega)
      | omega
      | (have h5 := hi5 i4 i5 i4_post i5_post
         have h3 : i3.val < 2 ^ (7 - l.val) := by omega
         have : i3.val * i5.val ≤ 2 ^ (7 - l.val) * 2 ^ (8 * l.val) := by
           rw [h5]; exact Nat.mul_le_mul_right _ (by omega)
         first
         | omega
         | (rw [i7_post] at i8_post; omega))

/-- $\mathcal{E}^{-1}$: the Rust `decode_nat bs pos` is jam-lean's `PVM.Blob.decodeNat?` on the octets of
    `bs` (as a `ByteArray`), at offset `pos`: the same value and next offset, or `none` exactly
    when jam-lean gives `none` (no octet at `pos`, too few octets, or a non-canonical encoding). -/
theorem decode_nat_spec (bs : Slice U8) (pos : Usize) :
    decode_nat bs pos ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = PVM.Blob.decodeNat? (blob bs) pos.val ⦄ := by
  unfold decode_nat
  rw [blob, Spec.Codec.decodeNat?_ofList]
  have hlenS : (sbytes bs).length = bs.val.length := by simp
  by_cases hp : pos.val < (sbytes bs).length
  swap
  · have hge : pos ≥ bs.len := by rw [hlenS] at hp; scalar_tac
    rw [dite_eq_right hp, ite_eq_left hge]; simp
  · have hge : ¬ pos ≥ bs.len := by rw [hlenS] at hp; scalar_tac
    rw [dite_eq_left hp, ite_eq_right hge]
    step with Slice.index_usize_spec as ⟨b0, hb0⟩
    step with leading_ones_spec as ⟨l, hl⟩
    have hbyte : (sbytes bs)[pos.val] = UInt8.ofNat b0.val := by simp [sbytes, hb0]
    have hb0n : (UInt8.ofNat b0.val).toNat = b0.val := by simp
    simp only [hbyte, hl]
    have hl8 : l.val ≤ 8 := hl ▸ Spec.Codec.leadingOnes_le _
    simp only [hb0n]
    -- jam-lean's length `N` and value `X`; the Rust computes the same.
    generalize hN : (if l.val = 8 then 8 else l.val) = N
    generalize hX : (if l.val = 8 then PVM.Num.decodeLE (((sbytes bs).drop (pos.val + 1)).take N)
      else (b0.val - (2 ^ 8 - 2 ^ (8 - l.val))) * 2 ^ (8 * l.val) +
        PVM.Num.decodeLE (((sbytes bs).drop (pos.val + 1)).take N)) = X
    have hN8 : N ≤ 8 := by rw [← hN]; split <;> omega
    have hn : (if l = 8#usize then ok 8#usize else ok l : Result Usize) ⦃ n => n.val = N ⦄ := by
      rw [← hN]; by_cases h8 : l = 8#usize
      · simp [h8]
      · have : l.val ≠ 8 := fun h => h8 (by scalar_tac)
        simp [h8, this]
    step with hn as ⟨n, hnv⟩
    step*
    · -- too few octets
      have : ¬ pos.val + 1 + N ≤ bs.val.length := by scalar_tac
      simp [this]
    all_goals
      have hbig : pos.val + 1 + N ≤ (sbytes bs).length := by rw [hlenS]; scalar_tac
      have hxX : x.val = X := by
        rw [x_post, ← hX, ← hN]; by_cases h : l.val = 8 <;> simp [h]
      have henc : enc.val.map (fun b => UInt8.ofNat b.val) = JAM.Codec.nat X := by
        simpa [hxX] using enc_post
      have hlenL : ((sbytes bs).drop pos.val |>.take (1 + N)).length = 1 + N := by simp; omega
      try simp only [hbig, ite_true]
      have hderef : (alloc.vec.Vec.deref enc).val = enc.val := by simp [alloc.vec.Vec.deref]
      first
      | -- hbound
        (have h1 : enc.len = i5 := by
           by_contra hc; exact ‹¬(enc.len != i5) = true› (by simp [bne_iff_ne, hc])
         have : enc.val.length = n.val + 1 := by
           have := congrArg UScalar.val h1; simp at this; scalar_tac
         rw [hderef]; omega)
      | -- success
        (have h1 : enc.len = i5 := by
           by_contra hc; exact ‹¬(enc.len != i5) = true› (by simp [bne_iff_ne, hc])
         have hlen : enc.val.length = 1 + N := by
           have := congrArg UScalar.val h1; simp at this; scalar_tac
         have heq : JAM.Codec.nat X = ((sbytes bs).drop pos.val).take (1 + N) := by
           rw [← henc, sbytes_def, ← hlen, map_eq_take_drop_iff]
           have := (‹b1 = true ↔ _›).mp ‹b1 = true›
           simpa [hderef] using this
         simp only [heq, ite_true, hxX, Option.map_some]
         congr 2; scalar_tac)
      | -- the octets differ from ℰ(x)
        (have h1 : enc.len = i5 := by
           by_contra hc; exact ‹¬(enc.len != i5) = true› (by simp [bne_iff_ne, hc])
         have hlen : enc.val.length = 1 + N := by
           have := congrArg UScalar.val h1; simp at this; scalar_tac
         have hne : JAM.Codec.nat X ≠ ((sbytes bs).drop pos.val).take (1 + N) := by
           intro heq
           rw [← henc, sbytes_def, ← hlen, map_eq_take_drop_iff] at heq
           have : b1 = true := (‹b1 = true ↔ _›).mpr (by simpa [hderef] using heq)
           simp_all
         rw [sbytes_def] at hne; simp [hne])
      | -- ℰ(x) has the wrong length
        (have hne : JAM.Codec.nat X ≠ ((sbytes bs).drop pos.val).take (1 + N) := by
           intro heq
           have := congrArg List.length heq
           rw [← henc, hlenL, List.length_map] at this
           have hh := ‹(enc.len != i5) = true›
           simp at hh
           scalar_tac
         rw [sbytes_def] at hne; simp [hne])

/-! ## Composite types -/

/-- A hash (a Rust `[u8; 32]`) is appended as itself: $\mathcal{E}(h) = h$. -/
@[step]
theorem encode_hash_spec (h : Std.Array U8 32#usize) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 32 ≤ Usize.max) :
    encode_hash h out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.blob (ablob h) ⦄ := by
  unfold encode_hash
  step*
  simp [out'_post, s_post, Spec.Codec.blob_eq, Array.to_slice]

/-- The `WorkResult` instance of `Encode` refines jam-lean's `WorkResult.encode` ($O$). -/
theorem workResult_encode_refines :
    EncodeRefines WorkResult.Insts.Jam_codecEncode (fun r => (workResult r).encode) := by
  intro r out hlen
  simp only [WorkResult.Insts.Jam_codecEncode.encode]
  cases r with
  | Ok o =>
    simp only [workResult, Spec.Codec.workResult_ok, List.length_append] at hlen ⊢
    have h1 := encode_nat_spec_fit 0#u64 out (by simpa using (by omega : out.val.length +
      (JAM.Codec.nat 0).length ≤ Usize.max))
    step with h1 as ⟨out1, h1post⟩
    have hl1 := congrArg List.length h1post
    simp only [bytes_def, List.length_map, List.length_append] at hl1
    have hblob : blob (alloc.vec.Vec.deref o) = vblob o := by
      simp [blob, vblob, alloc.vec.Vec.deref, sbytes, bytes]
    have h2 := encode_var_spec_fit (alloc.vec.Vec.deref o) out1 (by rw [hblob]; omega)
    step with h2 as ⟨out2, h2post⟩
    rw [h2post, h1post, hblob, List.append_assoc]
  | Err e =>
    cases e <;> simp only [workResult, workError, Spec.Codec.workResult_err] at hlen ⊢ <;>
      (refine encode_nat_spec_fit _ out ?_; simpa using hlen)

theorem blob_ablob_length (h : Std.Array U8 32#usize) : (JAM.Codec.blob (ablob h)).length = 32 := by
  simp [Spec.Codec.blob_eq]

/-- The `WorkDigest` instance of `Encode` refines jam-lean's `WorkDigest.encode`. -/
theorem workDigest_encode_refines :
    EncodeRefines WorkDigest.Insts.Jam_codecEncode (fun d => (workDigest d).encode) := by
  intro d out hlen
  simp only [WorkDigest.Insts.Jam_codecEncode.encode]
  simp only [workDigest, Spec.Codec.workDigest_eq, List.length_append, Spec.Codec.length_fixed,
    blob_ablob_length] at hlen ⊢
  step as ⟨i, hi⟩
  have hiv : i.val = d.service.val := by
    rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  step with encode_fixed_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step with encode_hash_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [blob_ablob_length] at l2
  step with encode_hash_spec as ⟨out3, h3⟩
  have l3 := bytes_length_of h3; rw [blob_ablob_length] at l3
  step with encode_fixed_spec as ⟨out4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  have h5 := workResult_encode_refines d.result out4
    (by show _ + ((workResult d.result).encode).length ≤ _; omega)
  step with h5 as ⟨out5, h5p⟩
  have l5 := bytes_length_of h5p
  have h6 := encode_nat_spec_fit d.gas_used out5 (by omega)
  step with h6 as ⟨out6, h6p⟩
  have l6 := bytes_length_of h6p
  have h7 := encode_nat_spec_fit d.import_count out6 (by omega)
  step with h7 as ⟨out7, h7p⟩
  have l7 := bytes_length_of h7p
  have h8 := encode_nat_spec_fit d.extrinsic_count out7 (by omega)
  step with h8 as ⟨out8, h8p⟩
  have l8 := bytes_length_of h8p
  have h9 := encode_nat_spec_fit d.extrinsic_size out8 (by omega)
  step with h9 as ⟨out9, h9p⟩
  have l9 := bytes_length_of h9p
  have h10 := encode_nat_spec_fit d.export_count out9 (by omega)
  step with h10 as ⟨out10, h10p⟩
  rw [h10p, h9p, h8p, h7p, h6p, h5p, h4, h3, h2, h1, hiv]
  simp only [List.append_assoc]

/-- The `[u8; 32]` (hash) instance of `Encode` refines $\mathcal{E}(h) = h$. -/
theorem hash_encode_refines : EncodeRefines ArrayU832.Insts.Jam_codecEncode hashList := by
  intro h out hlen
  simp only [ArrayU832.Insts.Jam_codecEncode, ArrayU832.Insts.Jam_codecEncode.encode]
  have := encode_hash_spec h out (by simpa [hashList] using hlen)
  simpa [hashList, Spec.Codec.blob_eq] using this

/-- The `RefineContext` instance of `Encode` refines jam-lean's `RefineContext.encode`, for a context
    whose prerequisite set is held in strictly ascending order (the Rust type's invariant). -/
theorem refineContext_encode_refines (x : RefineContext)
    (hsorted : (x.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (out : alloc.vec.Vec U8) (hlen : out.val.length + (refineContext x).encode.length ≤ Usize.max) :
    RefineContext.Insts.Jam_codecEncode.encode x out ⦃ out' =>
      bytes out' = bytes out ++ (refineContext x).encode ⦄ := by
  unfold RefineContext.Insts.Jam_codecEncode.encode
  have hset : JAM.Codec.varHashSet (hashSet x.prerequisites) =
      JAM.Codec.varSeq hashList x.prerequisites.val := by
    rw [Spec.Codec.varHashSet_eq, hashSet, Spec.toList_ofList_of_sorted _ hsorted, Spec.Codec.varSeq_map]
  simp only [refineContext, Spec.Codec.refineContext_eq, hset, List.length_append,
    Spec.Codec.length_fixed, blob_ablob_length] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step as ⟨i, hi⟩
  have hiv : i.val = x.anchor_slot.val := by
    rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  step with encode_fixed_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step with encode_hash_spec as ⟨out3, h3⟩
  have l3 := bytes_length_of h3; rw [blob_ablob_length] at l3
  step with encode_hash_spec as ⟨out4, h4⟩
  have l4 := bytes_length_of h4; rw [blob_ablob_length] at l4
  step with encode_hash_spec as ⟨out5, h5⟩
  have l5 := bytes_length_of h5; rw [blob_ablob_length] at l5
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = x.lookup_anchor_slot.val := by
    rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  step with encode_fixed_spec as ⟨out6, h6⟩
  have l6 := bytes_length_of h6; rw [Spec.Codec.length_fixed] at l6
  step with encode_hash_spec as ⟨out7, h7⟩
  have l7 := bytes_length_of h7; rw [blob_ablob_length] at l7
  have hderef : (alloc.vec.Vec.deref x.prerequisites).val = x.prerequisites.val := by
    simp [alloc.vec.Vec.deref]
  have h8 := encode_var_seq_spec_fit ArrayU832.Insts.Jam_codecEncode hashList hash_encode_refines
    (alloc.vec.Vec.deref x.prerequisites) out7 (by rw [hderef]; omega)
  step with h8 as ⟨out8, h8p⟩
  rw [h8p, hderef, h7, h6, h5, h4, h3, h2, h1, hiv, hi1v]
  simp only [List.append_assoc]

/-- A cast of an unsigned scalar to `u64` keeps its value. -/
theorem cast_u64_val {ty : UScalarTy} (x : UScalar ty) (h : ty.numBits ≤ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by simpa [UScalarTy.numBits] using h))

/-- The `ImportSpec` instance of `Encode` refines jam-lean's $I$. -/
theorem importSpec_encode_refines :
    EncodeRefines ImportSpec.Insts.Jam_codecEncode (fun x => JAM.encodeImport (importSpec x)) := by
  intro x out hlen
  simp only [ImportSpec.Insts.Jam_codecEncode, ImportSpec.Insts.Jam_codecEncode.encode]
  obtain ⟨root, index⟩ := x
  cases root with
  | Root h =>
    simp only [importSpec, Spec.Codec.encodeImport_root, List.length_append, blob_ablob_length,
      Spec.Codec.length_fixed] at hlen ⊢
    step with encode_hash_spec as ⟨out1, h1⟩
    have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
    step as ⟨i, hi⟩
    have hiv : i.val = index.val := by rw [hi]; exact cast_u64_val _ (by decide)
    step with encode_fixed_spec as ⟨out2, h2⟩
    rw [h2, h1, hiv, List.append_assoc]
  | Package r =>
    simp only [importSpec, Spec.Codec.encodeImport_package, List.length_append, blob_ablob_length,
      Spec.Codec.length_fixed] at hlen ⊢
    step with encode_hash_spec as ⟨out1, h1⟩
    have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
    step as ⟨i, hi⟩
    have hiv : i.val = index.val := by rw [hi]; exact cast_u64_val _ (by decide)
    step as ⟨i1, hi1⟩
    step with encode_fixed_spec as ⟨out2, h2⟩
    rw [h2, h1, hi1, hiv, List.append_assoc]

/-- The `ExtrinsicSpec` instance of `Encode` refines $h \frown \mathcal{E}_4(l)$. -/
theorem extrinsicSpec_encode_refines :
    EncodeRefines ExtrinsicSpec.Insts.Jam_codecEncode
      (fun x => JAM.Codec.blob (extrinsicSpec x).1 ++ JAM.Codec.fixed 4 (extrinsicSpec x).2) := by
  intro x out hlen
  simp only [ExtrinsicSpec.Insts.Jam_codecEncode, ExtrinsicSpec.Insts.Jam_codecEncode.encode,
    extrinsicSpec, List.length_append, blob_ablob_length, Spec.Codec.length_fixed] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step as ⟨i, hi⟩
  have hiv : i.val = x.len.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  rw [h2, h1, hiv, List.append_assoc]

/-- The `WorkItem` instance of `Encode` refines jam-lean's `WorkItem.encode`. -/
theorem workItem_encode_refines :
    EncodeRefines WorkItem.Insts.Jam_codecEncode (fun w => (workItem w).encode) := by
  intro w out hlen
  simp only [WorkItem.Insts.Jam_codecEncode, WorkItem.Insts.Jam_codecEncode.encode]
  simp only [workItem, Spec.Codec.workItem_eq, Spec.Codec.varSeq_map_comp, List.length_append,
    Spec.Codec.length_fixed, blob_ablob_length] at hlen ⊢
  step as ⟨i, hi⟩
  have hiv : i.val = w.service.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step with encode_hash_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [blob_ablob_length] at l2
  step with encode_fixed_spec as ⟨out3, h3⟩
  have l3 := bytes_length_of h3; rw [Spec.Codec.length_fixed] at l3
  step with encode_fixed_spec as ⟨out4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = w.export_count.val := by rw [hi1]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out5, h5⟩
  have l5 := bytes_length_of h5; rw [Spec.Codec.length_fixed] at l5
  have hblob : blob (alloc.vec.Vec.deref w.payload) = vblob w.payload := by
    simp [blob, vblob, alloc.vec.Vec.deref, sbytes, bytes]
  have h6 := encode_var_spec_fit (alloc.vec.Vec.deref w.payload) out5 (by rw [hblob]; omega)
  step with h6 as ⟨out6, h6p⟩
  rw [hblob] at h6p
  have l6 := bytes_length_of h6p
  have hd1 : (alloc.vec.Vec.deref w.import_segments).val = w.import_segments.val := by
    simp [alloc.vec.Vec.deref]
  have h7 := encode_var_seq_spec_fit _ _ importSpec_encode_refines
    (alloc.vec.Vec.deref w.import_segments) out6 (by rw [hd1]; omega)
  step with h7 as ⟨out7, h7p⟩
  rw [hd1] at h7p
  have l7 := bytes_length_of h7p
  have hd2 : (alloc.vec.Vec.deref w.extrinsics).val = w.extrinsics.val := by
    simp [alloc.vec.Vec.deref]
  have h8 := encode_var_seq_spec_fit _ _ extrinsicSpec_encode_refines
    (alloc.vec.Vec.deref w.extrinsics) out7 (by rw [hd2]; omega)
  step with h8 as ⟨out8, h8p⟩
  rw [hd2] at h8p
  rw [h8p, h7p, h6p, h5, h4, h3, h2, h1, hiv, hi1v]
  simp only [List.append_assoc]

/-- The `AvailabilitySpec` instance of `Encode` refines jam-lean's `AvailabilitySpec.encode`. -/
theorem availabilitySpec_encode_refines :
    EncodeRefines AvailabilitySpec.Insts.Jam_codecEncode (fun x => (availabilitySpec x).encode) := by
  intro x out hlen
  simp only [AvailabilitySpec.Insts.Jam_codecEncode, AvailabilitySpec.Insts.Jam_codecEncode.encode,
    availabilitySpec, Spec.Codec.availabilitySpec_eq, List.length_append, blob_ablob_length,
    Spec.Codec.length_fixed] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step as ⟨i, hi⟩
  have hiv : i.val = x.bundle_length.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step with encode_hash_spec as ⟨out3, h3⟩
  have l3 := bytes_length_of h3; rw [blob_ablob_length] at l3
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = x.erasure_shards.val := by rw [hi1]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  step with encode_hash_spec as ⟨out5, h5⟩
  have l5 := bytes_length_of h5; rw [blob_ablob_length] at l5
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = x.segment_count.val := by rw [hi2]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out6, h6⟩
  rw [h6, h5, h4, h3, h2, h1, hiv, hi1v, hi2v]
  simp only [List.append_assoc]

/-- The `HashPair` instance of `Encode` refines $\mathcal{E}(k) \frown \mathcal{E}(v)$. -/
theorem hashPair_encode_refines :
    EncodeRefines HashPair.Insts.Jam_codecEncode (fun p => (hashPair p).1 ++ (hashPair p).2) := by
  intro p out hlen
  simp only [HashPair.Insts.Jam_codecEncode, HashPair.Insts.Jam_codecEncode.encode, hashPair,
    hashList, List.length_append, ablob_toList, List.length_map] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step with encode_hash_spec as ⟨out2, h2⟩
  rw [h2, h1, List.append_assoc]
  simp [Spec.Codec.blob_eq]

/-- The `WorkReport` instance of `Encode` refines jam-lean's `WorkReport.encode`, for a report whose
    context's prerequisite set and segment-root lookup are held in strictly ascending order (the Rust
    types' invariants). -/
theorem workReport_encode_refines (r : WorkReport)
    (hsorted : (r.context.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (hkeys : (r.segment_root_lookup.val.map hashPair).Pairwise
      (fun a b => compare a.1 b.1 = .lt))
    (out : alloc.vec.Vec U8) (hlen : out.val.length + (workReport r).encode.length ≤ Usize.max) :
    WorkReport.Insts.Jam_codecEncode.encode r out ⦃ out' =>
      bytes out' = bytes out ++ (workReport r).encode ⦄ := by
  unfold WorkReport.Insts.Jam_codecEncode.encode
  have hdict : JAM.Codec.varHashDict (hashDict r.segment_root_lookup) =
      JAM.Codec.varSeq (fun p => (hashPair p).1 ++ (hashPair p).2) r.segment_root_lookup.val := by
    rw [Spec.Codec.varHashDict_eq, hashDict, Spec.toList_ofList_of_sorted_keys _ hkeys,
      Spec.Codec.varSeq_map_comp]
  simp only [workReport, Spec.Codec.workReport_eq, hdict, Spec.Codec.varSeq_map_comp,
    List.length_append, blob_ablob_length] at hlen ⊢
  have h1 := availabilitySpec_encode_refines r.spec out (by beta_reduce; omega)
  step with h1 as ⟨out1, h1p⟩
  have l1 := bytes_length_of h1p
  have h2 := refineContext_encode_refines r.context hsorted out1 (by omega)
  step with h2 as ⟨out2, h2p⟩
  have l2 := bytes_length_of h2p
  step as ⟨i, hi⟩
  have hiv : i.val = r.core.val := by rw [hi]; exact cast_u64_val _ (by decide)
  have h3 := encode_nat_spec_fit i out2 (by rw [hiv]; omega)
  step with h3 as ⟨out3, h3p⟩
  rw [hiv] at h3p
  have l3 := bytes_length_of h3p
  step with encode_hash_spec as ⟨out4, h4⟩
  have l4 := bytes_length_of h4; rw [blob_ablob_length] at l4
  have h5 := encode_nat_spec_fit r.auth_gas_used out4 (by omega)
  step with h5 as ⟨out5, h5p⟩
  have l5 := bytes_length_of h5p
  have hblob : blob (alloc.vec.Vec.deref r.auth_trace) = vblob r.auth_trace := by
    simp [blob, vblob, alloc.vec.Vec.deref, sbytes, bytes]
  have h6 := encode_var_spec_fit (alloc.vec.Vec.deref r.auth_trace) out5 (by rw [hblob]; omega)
  step with h6 as ⟨out6, h6p⟩
  rw [hblob] at h6p
  have l6 := bytes_length_of h6p
  have hd1 : (alloc.vec.Vec.deref r.segment_root_lookup).val = r.segment_root_lookup.val := by
    simp [alloc.vec.Vec.deref]
  have h7 := encode_var_seq_spec_fit _ _ hashPair_encode_refines
    (alloc.vec.Vec.deref r.segment_root_lookup) out6 (by rw [hd1]; omega)
  step with h7 as ⟨out7, h7p⟩
  rw [hd1] at h7p
  have l7 := bytes_length_of h7p
  have hd2 : (alloc.vec.Vec.deref r.digests).val = r.digests.val := by simp [alloc.vec.Vec.deref]
  have h8 := encode_var_seq_spec_fit _ _ workDigest_encode_refines
    (alloc.vec.Vec.deref r.digests) out7 (by rw [hd2]; omega)
  step with h8 as ⟨out8, h8p⟩
  rw [hd2] at h8p
  rw [h8p, h7p, h6p, h5p, h4, h3p, h2p, h1p]
  simp only [List.append_assoc]

/-! ## Order checks of sets and dictionaries -/

@[simp] theorem hashList_length (h : Std.Array U8 32#usize) : (hashList h).length = 32 := by
  simp [hashList]

theorem hashList_getElem (h : Std.Array U8 32#usize) (i : Nat) (hi : i < (hashList h).length) :
    (hashList h)[i] = UInt8.ofNat (h.val[i]'(by simpa [hashList] using hi)).val := by
  simp [hashList]

/-- Loop of `hash_lt`: from index `i`, it says whether the hashes' remaining octets are in order. -/
theorem hash_lt_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32) :
    hash_lt_loop a b i ⦃ r =>
      (r = true ↔ compare ((hashList a).drop i.val) ((hashList b).drop i.val) = .lt) ⦄ := by
  unfold hash_lt_loop
  split
  · have hi32 : i.val < 32 := by scalar_tac
    have hdrop : ∀ h : Std.Array U8 32#usize, (hashList h).drop i.val =
        UInt8.ofNat (h.val[i.val]'(by scalar_tac)).val :: (hashList h).drop (i.val + 1) := by
      intro h
      rw [List.drop_eq_getElem_cons (by simp; omega), hashList_getElem]
    step*
    · have hne : i1 ≠ i2 := by simpa using ‹(i1 != i2) = true›
      have hne' : UInt8.ofNat i1.val ≠ UInt8.ofNat i2.val := by
        intro h; apply hne
        have := (map_ofNat_inj [i1] [i2]).mp (by simpa using h)
        simpa using this
      rw [hdrop a, hdrop b, ← i1_post, ← i2_post, Spec.compare_cons_ne _ _ _ _ hne']
      have h1 : (UInt8.ofNat i1.val).toNat = i1.val := by simp
      have h2 : (UInt8.ofNat i2.val).toNat = i2.val := by simp
      rw [h1, h2]; simp [UScalar.lt_equiv]
    · have heq : i1 = i2 := by
        by_contra h; exact ‹¬(i1 != i2) = true› (by simp [bne_iff_ne, h])
      rw [‹r = true ↔ _›, hdrop a, hdrop b, ← i1_post, ← i2_post, heq, Spec.compare_cons_eq,
        i3_post]
  · have : i.val = 32 := by scalar_tac
    simp [this]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

/-- `hash_lt a b` is jam-lean's order on octet sequences: `compare` of the hashes' octets is `.lt`. -/
@[step]
theorem hash_lt_spec (a b : Std.Array U8 32#usize) :
    hash_lt a b ⦃ r => (r = true ↔ compare (hashList a) (hashList b) = .lt) ⦄ := by
  have := hash_lt_loop_spec a b 0#usize (by simp)
  simpa using this

/-- Loop of `strictly_ascending`: from index `i ≥ 1`, it says whether every adjacent pair from
    `(i - 1, i)` on is in order. -/
theorem strictly_ascending_loop_spec (v : Slice (Std.Array U8 32#usize)) (i : Usize)
    (hi : 1 ≤ i.val) :
    strictly_ascending_loop v i ⦃ r => (r = true ↔ ∀ j (hj : j + 1 < v.val.length), i.val ≤ j + 1 →
      compare (hashList v.val[j]) (hashList v.val[j + 1]) = .lt) ⦄ := by
  unfold strictly_ascending_loop
  dsimp only
  split
  · step*
  · simp only [WP.spec_ok, true_iff]
    intro j hj hij; scalar_tac
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

/-- `HashSet::from_sorted v` returns `Some v` exactly when `v` is strictly ascending in jam-lean's
    order on octet sequences, and `None` otherwise. So every `HashSet` built through it satisfies the
    `hsorted` precondition of `refineContext_encode_refines` and `workReport_encode_refines`. -/
theorem hashSet_from_sorted_spec (v : alloc.vec.Vec (Std.Array U8 32#usize)) :
    HashSet.from_sorted v ⦃ r =>
      (∀ s, r = some s → s = v ∧ (v.val.map hashList).Pairwise (fun a b => compare a b = .lt)) ∧
      (r = none → ¬ (v.val.map hashList).Pairwise (fun a b => compare a b = .lt)) ⦄ := by
  unfold HashSet.from_sorted
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hl := strictly_ascending_loop_spec (alloc.vec.Vec.deref v) 1#usize (by simp)
  step with hl as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok, Option.some.injEq, forall_eq', true_and, reduceCtorEq, false_implies,
      and_true]
    rw [← hd]
    exact Spec.pairwise_of_adjacent hashList _ (fun j hj => (hb.mp ‹_›) j hj (by simp))
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and]
    intro _ hsort
    rw [← hd] at hsort
    exact ‹¬ b = true› (hb.mpr (fun j hj _ => Spec.adjacent_of_pairwise hashList _ hsort j hj))

/-- Loop of `keys_strictly_ascending`: from index `i ≥ 1`, it says whether every adjacent pair of keys
    from `(i - 1, i)` on is in order. -/
theorem keys_strictly_ascending_loop_spec (v : Slice HashPair) (i : Usize) (hi : 1 ≤ i.val) :
    keys_strictly_ascending_loop v i ⦃ r => (r = true ↔ ∀ j (hj : j + 1 < v.val.length),
      i.val ≤ j + 1 → compare (hashList v.val[j].key) (hashList v.val[j + 1].key) = .lt) ⦄ := by
  unfold keys_strictly_ascending_loop
  dsimp only
  split
  · step*
  · simp only [WP.spec_ok, true_iff]
    intro j hj hij; scalar_tac
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

/-- `HashDict::from_sorted v` returns `Some v` exactly when `v`'s keys are strictly ascending in
    jam-lean's order on octet sequences, and `None` otherwise. So every `HashDict` built through it
    satisfies the `hkeys` precondition of `workReport_encode_refines`. -/
theorem hashDict_from_sorted_spec (v : alloc.vec.Vec HashPair) :
    HashDict.from_sorted v ⦃ r =>
      (∀ s, r = some s → s = v ∧
        (v.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)) ∧
      (r = none → ¬ (v.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)) ⦄ := by
  unfold HashDict.from_sorted
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hkey : ∀ l : List HashPair, (l.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt) ↔
      (l.map (fun p => hashList p.key)).Pairwise (fun a b => compare a b = .lt) := by
    intro l; simp [List.pairwise_map, hashPair]
  have hl := keys_strictly_ascending_loop_spec (alloc.vec.Vec.deref v) 1#usize (by simp)
  step with hl as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok, Option.some.injEq, forall_eq', true_and, reduceCtorEq, false_implies,
      and_true]
    rw [← hd, hkey]
    exact Spec.pairwise_of_adjacent (fun p => hashList p.key) _ (fun j hj => (hb.mp ‹_›) j hj (by simp))
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and]
    intro _ hsort
    rw [← hd, hkey] at hsort
    exact ‹¬ b = true› (hb.mpr (fun j hj _ =>
      Spec.adjacent_of_pairwise (fun p => hashList p.key) _ hsort j hj))


/-- `HashSet::as_slice` returns the set's elements in jam-lean's ascending order: bridged, they are
    `(Bridge.hashSet s).toList`. Under `hsorted`, which `hashSet_from_sorted_spec` establishes for every
    set the API builds. -/
theorem hashSet_as_slice_spec (s : HashSet)
    (hsorted : (s.val.map hashList).Pairwise (fun a b => compare a b = .lt)) :
    HashSet.as_slice s ⦃ r => r.val.map hashList = (Bridge.hashSet s).toList ⦄ := by
  unfold HashSet.as_slice
  simp only [WP.spec_ok, alloc.vec.Vec.deref, Bridge.hashSet]
  simpa using (Spec.toList_ofList_of_sorted _ hsorted).symm

/-- `HashDict::as_slice` returns the dictionary's entries in jam-lean's ascending key order: bridged,
    they are `(Bridge.hashDict d).toList`. Under `hkeys`, which `hashDict_from_sorted_spec` establishes
    for every dictionary the API builds. -/
theorem hashDict_as_slice_spec (d : HashDict)
    (hkeys : (d.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)) :
    HashDict.as_slice d ⦃ r => r.val.map hashPair = (Bridge.hashDict d).toList ⦄ := by
  unfold HashDict.as_slice
  simp only [WP.spec_ok, alloc.vec.Vec.deref, Bridge.hashDict]
  simpa using (Spec.toList_ofList_of_sorted_keys _ hkeys).symm

/-! ## Guarantees, assurances and availability assignments -/

/-- Appending a 64-octet signature: $\mathcal{E}(s) = s$. -/
theorem encode_signature_spec (sg : Std.Array U8 64#usize) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 64 ≤ Usize.max) :
    encode_signature sg out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.blob (ablob sg) ⦄ := by
  unfold encode_signature
  step*
  simp [out'_post, s1_post, Spec.Codec.blob_eq, Array.to_slice]

theorem blob_ablob64_length (h : Std.Array U8 64#usize) : (JAM.Codec.blob (ablob h)).length = 64 := by
  simp [Spec.Codec.blob_eq]

/-- The value of octet `k` of $\mathcal{E}$(bits), from bit `i` on with accumulator `a`. -/
def bitsAcc (bs : List Bool) (k : Nat) (i n a : Nat) : Nat :=
  (List.range' i n).foldl (fun acc j => acc + (if bs.getD (8 * k + j) false then 2 ^ j else 0)) a

theorem bitsAcc_lt (bs : List Bool) (k i n a : Nat) (ha : a < 2 ^ i) :
    bitsAcc bs k i n a < 2 ^ (i + n) := by
  induction n generalizing i a with
  | zero => simpa [bitsAcc] using ha
  | succ n ih =>
    simp only [bitsAcc, List.range'_succ, List.foldl_cons] at ih ⊢
    have : a + (if bs.getD (8 * k + i) false then 2 ^ i else 0) < 2 ^ (i + 1) := by
      split <;> rw [pow_succ] <;> omega
    have := ih (i + 1) _ this
    rwa [show i + 1 + n = i + (n + 1) by omega] at this

theorem bits_octet_loop_spec (bs : Slice Bool) (K : Nat) (base rem : Usize) (acc w : U8) (i : Usize)
    (hb : base.val = 8 * K) (hbl : base.val ≤ bs.length) (hr : rem.val = bs.length - base.val)
    (hi : i.val ≤ 8) (ha : acc.val < 2 ^ i.val) (hw : i.val < 8 → w.val = 2 ^ i.val) :
    bits_octet_loop bs base rem acc w i ⦃ r => r.val = bitsAcc bs.val K i.val (8 - i.val) acc.val ⦄ := by
  unfold bits_octet_loop
  split
  · have hi8 : i.val < 8 := by scalar_tac
    have hw' := hw hi8
    have hacc1 : (if i < rem then do
          let i1 ← base + i
          let b ← Slice.index_usize bs i1
          if b then acc + w else ok acc
        else ok acc) ⦃ a1 =>
        a1.val = acc.val + (if bs.val.getD (8 * K + i.val) false then 2 ^ i.val else 0) ⦄ := by
      split
      · rename_i hlt
        step as ⟨j, hj⟩
        have hjv : j.val = 8 * K + i.val := by rw [hj, hb]
        have hlt' : j.val < bs.val.length := by scalar_tac
        step as ⟨b, hb2⟩
        have hg : bs.val.getD (8 * K + i.val) false = b := by
          rw [← hjv, List.getD_eq_getElem _ _ hlt', hb2]
        rw [hg]
        split
        · rename_i hbt
          have hsum : acc.val + w.val < 256 := by
            rw [hw']; have : 2 ^ i.val + 2 ^ i.val ≤ 256 := by
              have : 2 ^ i.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            omega
          step as ⟨a1, ha1⟩
          simp [hbt, ha1, hw']
        · rename_i hbt
          simp [hbt]
      · rename_i hge
        have hge' : bs.val.length ≤ 8 * K + i.val := by scalar_tac
        have hg : bs.val.getD (8 * K + i.val) false = false := List.getD_eq_default _ _ hge'
        simp only [WP.spec_ok]; rw [hg]; simp
    apply Aeneas.Std.WP.spec_bind hacc1
    intro a1 ha1
    have hw1 : (if i < 7#usize then w * 2#u8 else ok w) ⦃ w1 =>
        i.val + 1 < 8 → w1.val = 2 ^ (i.val + 1) ⦄ := by
      split
      · rename_i h7
        have : w.val * 2 < 256 := by
          rw [hw']; have : 2 ^ i.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by scalar_tac)
          omega
        step as ⟨w1, hw1⟩
        rw [hw1, hw', pow_succ]
      · rename_i h7
        simp only [WP.spec_ok]; intro h; exfalso; scalar_tac
    apply Aeneas.Std.WP.spec_bind hw1
    intro w1 hw1v
    step as ⟨i3, hi3⟩
    have ha1lt : a1.val < 2 ^ (i.val + 1) := by
      rw [ha1, pow_succ]; split <;> omega
    step with bits_octet_loop_spec bs K base rem a1 w1 i3 hb hbl hr (by scalar_tac)
      (by rw [hi3]; exact ha1lt) (by rw [hi3]; exact hw1v) as ⟨r, hr2⟩
    rw [hr2, hi3, ha1]
    have hn : 8 - i.val = (8 - (i.val + 1)) + 1 := by omega
    rw [hn]
    simp only [bitsAcc, List.range'_succ, List.foldl_cons]
  · have : 8 - i.val = 0 := by scalar_tac
    simp [this, bitsAcc]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

/-- The value of octet `k` of $\mathcal{E}$(bits) (jam-lean `Codec.bits`). -/
def octetVal (bs : List Bool) (k : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (if bs.getD (8 * k + i) false then 2 ^ i else 0)) 0

theorem octetVal_lt (bs : List Bool) (k : Nat) : octetVal bs k < 256 := by
  have := bitsAcc_lt bs k 0 8 0 (by norm_num)
  simpa [bitsAcc, octetVal, List.range_eq_range'] using this

theorem bits_octet_spec (bs : Slice Bool) (k : Usize) (hk : 8 * k.val ≤ bs.length) :
    bits_octet bs k ⦃ r => r.val = octetVal bs.val k.val ⦄ := by
  unfold bits_octet
  step as ⟨base, hbase⟩
  step as ⟨rem, hrem⟩
  step with bits_octet_loop_spec bs k.val base rem 0#u8 1#u8 0#usize hbase (by scalar_tac)
    (by rw [hrem]; simp) (by simp) (by simp) (by simp) as ⟨r, hr⟩
  rw [hr]; simp [bitsAcc, octetVal, List.range_eq_range']

theorem encode_bits_loop_spec (bs : Slice Bool) (out : alloc.vec.Vec U8) (n k : Usize)
    (hn : n.val = (bs.length + 7) / 8) (hk : k.val ≤ n.val)
    (hlen : out.val.length + (n.val - k.val) ≤ Usize.max) :
    encode_bits_loop bs out n k ⦃ out' => bytes out' = bytes out ++
      (List.range' k.val (n.val - k.val)).map fun j => UInt8.ofNat (octetVal bs.val j) ⦄ := by
  unfold encode_bits_loop
  split
  · have hkn : k.val < n.val := by scalar_tac
    step with bits_octet_spec bs k (by scalar_tac) as ⟨o, ho⟩
    step as ⟨out1, hout1⟩
    step as ⟨k1, hk1⟩
    step with encode_bits_loop_spec bs out1 n k1 hn (by scalar_tac)
      (by rw [hout1]; simp; scalar_tac) as ⟨out2, hout2⟩
    rw [hout2, show n.val - k.val = (n.val - k1.val) + 1 by scalar_tac, List.range'_succ]
    simp [bytes_def, hout1, ho, hk1]
  · have : n.val - k.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}$ of a bit sequence: `encode_bits` appends jam-lean's `Codec.bits`. -/
theorem encode_bits_spec (bs : Slice Bool) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.bits bs.val).length ≤ Usize.max) :
    encode_bits bs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.bits bs.val ⦄ := by
  rw [Spec.Codec.bits_eq] at hlen ⊢
  simp only [List.length_map, List.length_range] at hlen
  unfold encode_bits
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  simp only [Slice.len_val] at hi1 hi3
  have hi4 : (if i3 = 0#usize then ok 0#usize else ok 1#usize) ⦃ i4 =>
      i4.val = if bs.length % 8 = 0 then 0 else 1 ⦄ := by
    split
    · rename_i h; have : i3.val = 0 := by rw [h]; rfl
      have h0 : bs.length % 8 = 0 := by omega
      simp only [WP.spec_ok, h0, ↓reduceIte]; rfl
    · rename_i h; have : i3.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
      have h0 : bs.length % 8 ≠ 0 := by omega
      simp only [WP.spec_ok, h0, ↓reduceIte]; rfl
  apply Aeneas.Std.WP.spec_bind hi4
  intro i4 hi4v
  have hnv : i1.val + i4.val = (bs.length + 7) / 8 := by
    rw [hi1, hi4v]; split <;> omega
  step as ⟨n, hn⟩
  step with encode_bits_loop_spec bs out n 0#usize (by rw [hn, hnv]) (by simp)
    (by simp; rw [hn, hnv]; simpa using hlen) as ⟨out', h⟩
  rw [h, hn, hnv]
  simp [octetVal, List.range_eq_range']

/-- The `Credential` instance of `Encode`: $\mathcal{E}_2(v) \frown s$. -/
theorem credential_encode_refines :
    EncodeRefines Credential.Insts.Jam_codecEncode
      (fun c => JAM.Codec.fixed 2 (credential c).1 ++ JAM.Codec.blob (credential c).2) := by
  intro c out hlen
  simp only [Credential.Insts.Jam_codecEncode, Credential.Insts.Jam_codecEncode.encode, credential,
    List.length_append, Spec.Codec.length_fixed, blob_ablob64_length] at hlen ⊢
  step as ⟨i, hi⟩
  have hiv : i.val = c.validator.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step with encode_signature_spec as ⟨out2, h2⟩
  rw [h2, h1, hiv, List.append_assoc]

/-- The `Guarantee` instance of `Encode` refines jam-lean's `Guarantee.encode`, for a report with
    the order invariants (`Bridge.ReportSorted`, established by the `HashSet`/`HashDict`
    constructors). -/
theorem guarantee_encode_refines (g : Guarantee) (hs : ReportSorted g.report)
    (out : alloc.vec.Vec U8) (hlen : out.val.length + (guarantee g).encode.length ≤ Usize.max) :
    Guarantee.Insts.Jam_codecEncode.encode g out ⦃ out' => bytes out' = bytes out ++ (guarantee g).encode ⦄ := by
  unfold Guarantee.Insts.Jam_codecEncode.encode
  have hcred : JAM.encodeCredential (g.credential.val.map credential) =
      JAM.Codec.varSeq (fun c => JAM.Codec.fixed 2 (credential c).1 ++ JAM.Codec.blob (credential c).2)
        g.credential.val := by
    rw [Spec.Codec.encodeCredential_eq, Spec.Codec.varSeq_map_comp]
  simp only [guarantee, Spec.Codec.guarantee_eq, hcred, List.length_append,
    Spec.Codec.length_fixed] at hlen ⊢
  have h1 := workReport_encode_refines g.report hs.1 hs.2 out (by omega)
  step with h1 as ⟨out1, h1p⟩
  have l1 := bytes_length_of h1p
  step as ⟨i, hi⟩
  have hiv : i.val = g.slot.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  have hd : (alloc.vec.Vec.deref g.credential).val = g.credential.val := by simp [alloc.vec.Vec.deref]
  have h3 := encode_var_seq_spec_fit _ _ credential_encode_refines (alloc.vec.Vec.deref g.credential)
    out2 (by rw [hd]; omega)
  step with h3 as ⟨out3, h3p⟩
  rw [h3p, h2, h1p, hiv, hd]
  simp only [List.append_assoc]

/-- The `Assurance` instance of `Encode`: $f \frown \mathcal{E}_2(v) \frown s$, the element encoding of
    jam-lean's `encodeAssurances`. -/
theorem assurance_encode_refines :
    EncodeRefines Assurance.Insts.Jam_codecEncode
      (fun a => JAM.Codec.bits (assurance a).bitfield ++ JAM.Codec.fixed 2 (assurance a).assurer ++
        JAM.Codec.blob (assurance a).signature) := by
  intro a out hlen
  simp only [Assurance.Insts.Jam_codecEncode, Assurance.Insts.Jam_codecEncode.encode, assurance,
    List.length_append, Spec.Codec.length_fixed, blob_ablob64_length] at hlen ⊢
  have hd : (alloc.vec.Vec.deref a.bitfield).val = a.bitfield.val := by simp [alloc.vec.Vec.deref]
  have h1 := encode_bits_spec (alloc.vec.Vec.deref a.bitfield) out (by rw [hd]; omega)
  step with h1 as ⟨out1, h1p⟩
  have l1 := bytes_length_of h1p
  step as ⟨i, hi⟩
  have hiv : i.val = a.assurer.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step with encode_signature_spec as ⟨out3, h3⟩
  rw [h3, h2, h1p, hiv, hd]
  simp only [List.append_assoc]

/-- The `AvailAssignment` instance of `Encode`: $\mathcal{E}(g) \frown \mathcal{E}_4(t)$, an entry of
    $\rho$'s serialization in jam-lean (`JAM/State.lean`). -/
theorem availAssignment_encode_refines (a : AvailAssignment) (hs : ReportSorted a.guarantee.report)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + ((availAssignment a).guarantee.encode ++
      JAM.Codec.fixed 4 (availAssignment a).time).length ≤ Usize.max) :
    AvailAssignment.Insts.Jam_codecEncode.encode a out ⦃ out' => bytes out' = bytes out ++
      ((availAssignment a).guarantee.encode ++ JAM.Codec.fixed 4 (availAssignment a).time) ⦄ := by
  unfold AvailAssignment.Insts.Jam_codecEncode.encode
  simp only [availAssignment, List.length_append, Spec.Codec.length_fixed] at hlen ⊢
  have h1 := guarantee_encode_refines a.guarantee hs out (by omega)
  step with h1 as ⟨out1, h1p⟩
  have l1 := bytes_length_of h1p
  step as ⟨i, hi⟩
  have hiv : i.val = a.time.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  rw [h2, h1p, hiv, List.append_assoc]
/-! ## The header -/

/-- The `ValidatorKeys` instance of `Encode` refines $b \frown e$. -/
theorem validatorKeys_encode_refines :
    EncodeRefines ValidatorKeys.Insts.Jam_codecEncode
      (fun k => JAM.Codec.blob (validatorKeys k).1 ++ JAM.Codec.blob (validatorKeys k).2) := by
  intro k out hlen
  simp only [ValidatorKeys.Insts.Jam_codecEncode, ValidatorKeys.Insts.Jam_codecEncode.encode,
    validatorKeys, List.length_append, blob_ablob_length] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step with encode_hash_spec as ⟨out2, h2⟩
  rw [h2, h1, List.append_assoc]

/-- The `Ticket` instance of `Encode` refines jam-lean's `Ticket.encode`. -/
theorem ticket_encode_refines :
    EncodeRefines Ticket.Insts.Jam_codecEncode (fun t => (ticket t).encode) := by
  intro t out hlen
  simp only [Ticket.Insts.Jam_codecEncode, Ticket.Insts.Jam_codecEncode.encode, ticket,
    Spec.Codec.ticket_eq, List.length_append, blob_ablob_length, Spec.Codec.length_fixed] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step as ⟨i, hi⟩
  have hiv : i.val = t.attempt.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  rw [h2, h1, hiv, List.append_assoc]

/-- $\mathcal{E}_E$: `encode_epoch_mark` appends jam-lean's `encodeEpochMark`. -/
theorem encode_epoch_mark_spec (m : Option EpochMark) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.encodeEpochMark (m.map epochMark)).length ≤ Usize.max) :
    encode_epoch_mark m out ⦃ out' =>
      bytes out' = bytes out ++ JAM.encodeEpochMark (m.map epochMark) ⦄ := by
  unfold encode_epoch_mark
  cases m with
  | none =>
    simp only [Option.map_none, Spec.Codec.encodeEpochMark_none] at hlen ⊢
    refine encode_nat_spec_fit _ out ?_; simpa using hlen
  | some m =>
    simp only [Option.map_some, Spec.Codec.encodeEpochMark_some, epochMark,
      Spec.Codec.varSeq_map_comp, List.length_append, blob_ablob_length] at hlen ⊢
    have h1 := encode_nat_spec_fit 1#u64 out (by simpa using (by omega :
      out.val.length + (JAM.Codec.nat 1).length ≤ Usize.max))
    step with h1 as ⟨out1, h1p⟩
    have l1 := bytes_length_of h1p
    step with encode_hash_spec as ⟨out2, h2⟩
    have l2 := bytes_length_of h2; rw [blob_ablob_length] at l2
    step with encode_hash_spec as ⟨out3, h3⟩
    have l3 := bytes_length_of h3; rw [blob_ablob_length] at l3
    have hd : (alloc.vec.Vec.deref m.validators).val = m.validators.val := by
      simp [alloc.vec.Vec.deref]
    have h4 := encode_var_seq_spec_fit _ _ validatorKeys_encode_refines
      (alloc.vec.Vec.deref m.validators) out3 (by rw [hd]; omega)
    step with h4 as ⟨out4, h4p⟩
    rw [hd] at h4p
    rw [h4p, h3, h2, h1p]
    simp only [List.append_assoc]

/-- $\mathcal{E}(¿\mathbf{H}_W)$: `encode_winners_mark` appends `opt (seq Ticket.encode)`. -/
theorem encode_winners_mark_spec (w : Option (alloc.vec.Vec Ticket)) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.opt (JAM.Codec.seq JAM.Ticket.encode)
      (w.map (fun ts => ts.val.map ticket))).length ≤ Usize.max) :
    encode_winners_mark w out ⦃ out' => bytes out' = bytes out ++
      JAM.Codec.opt (JAM.Codec.seq JAM.Ticket.encode) (w.map (fun ts => ts.val.map ticket)) ⦄ := by
  unfold encode_winners_mark
  cases w with
  | none =>
    simp only [Option.map_none, Spec.Codec.opt_none] at hlen ⊢
    step*
    simp [‹out'.val = _›]
  | some ts =>
    simp only [Option.map_some, Spec.Codec.opt_some, Spec.Codec.seq_map_comp, List.length_cons]
      at hlen ⊢
    step as ⟨out1, h1⟩
    have hd : (alloc.vec.Vec.deref ts).val = ts.val := by simp [alloc.vec.Vec.deref]
    have h2 := encode_seq_spec _ _ ticket_encode_refines (alloc.vec.Vec.deref ts) out1
      (by rw [hd, h1]; simp; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [hd] at h2p
    rw [h2p]; simp [h1]

/-- $\mathcal{E}_U$: `Header::encode_unsigned` appends jam-lean's `Header.encodeUnsigned`. -/
theorem header_encode_unsigned_spec (h : Header) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (header h).encodeUnsigned.length ≤ Usize.max) :
    Header.encode_unsigned h out ⦃ out' => bytes out' = bytes out ++ (header h).encodeUnsigned ⦄ := by
  unfold Header.encode_unsigned
  simp only [header, Spec.Codec.header_encodeUnsigned_eq, List.length_append, blob_ablob_length,
    Spec.Codec.length_fixed] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step with encode_hash_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [blob_ablob_length] at l2
  step with encode_hash_spec as ⟨out3, h3⟩
  have l3 := bytes_length_of h3; rw [blob_ablob_length] at l3
  step as ⟨i, hi⟩
  have hiv : i.val = h.slot.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  have h5 := encode_epoch_mark_spec h.epoch_mark out4 (by omega)
  step with h5 as ⟨out5, h5p⟩
  have l5 := bytes_length_of h5p
  have h6 := encode_winners_mark_spec h.winners_mark out5 (by omega)
  step with h6 as ⟨out6, h6p⟩
  have l6 := bytes_length_of h6p
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = h.author_index.val := by rw [hi1]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out7, h7⟩
  have l7 := bytes_length_of h7; rw [Spec.Codec.length_fixed] at l7
  have hvl : (JAM.Codec.blob (ablob h.vrf_sig)).length = 96 := by simp [Spec.Codec.blob_eq]
  step*
  have hb8 : bytes out8 = bytes out7 ++ JAM.Codec.blob (ablob h.vrf_sig) := by
    rw [Spec.Codec.blob_eq, ablob_toList]; simp [bytes, out8_post, s_post, Array.to_slice]
  have l8 := bytes_length_of hb8; rw [hvl] at l8
  have hd : (alloc.vec.Vec.deref h.offenders_mark).val = h.offenders_mark.val := by
    simp [alloc.vec.Vec.deref]
  have hoff : JAM.Codec.varSeq JAM.Codec.blob (h.offenders_mark.val.map ablob) =
      JAM.Codec.varSeq hashList h.offenders_mark.val := by
    rw [Spec.Codec.varSeq_map_comp]; congr 1
  have h9 := encode_var_seq_spec_fit _ _ hash_encode_refines
    (alloc.vec.Vec.deref h.offenders_mark) out8 (by rw [hd, ← hoff]; omega)
  step with h9 as ⟨out9, h9p⟩
  rw [hd, ← hoff] at h9p
  rw [h9p, hb8, h7, h6p, h5p, h4, h3, h2, h1, hiv, hi1v]
  simp only [List.append_assoc]

/-- The `Header` instance of `Encode` refines jam-lean's `Header.encode`. -/
theorem header_encode_refines :
    EncodeRefines Header.Insts.Jam_codecEncode (fun h => (header h).encode) := by
  intro h out hlen
  simp only [Header.Insts.Jam_codecEncode, Header.Insts.Jam_codecEncode.encode,
    Spec.Codec.header_eq, List.length_append] at hlen ⊢
  have h1 := header_encode_unsigned_spec h out (by omega)
  step with h1 as ⟨out1, h1p⟩
  have l1 := bytes_length_of h1p
  have hsl : (JAM.Codec.blob (header h).sealSig).length = 96 := by
    simp [header, Spec.Codec.blob_eq]
  step*
  have hb : bytes out' = bytes out1 ++ JAM.Codec.blob (ablob h.seal_sig) := by
    rw [Spec.Codec.blob_eq, ablob_toList]; simp [bytes, out'_post, s_post, Array.to_slice]
  rw [hb, h1p, List.append_assoc]; rfl

end Refines.JamCodec
