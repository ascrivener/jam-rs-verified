import Generated.JamBlock.Funs
import Bridge.JamBlockSerialize
import Spec.StateSerialize
import Refines.JamCodec
import Refines.JamAccount
import Refines.JamCollections
import Bridge.JamAssurances

/-! # State serialization $T(\sigma)$ (`crates/jam-block/src/serialize.rs`): the components

Each component of `JAM.State.serializeList` that the Rust computes, proved equal to jam-lean's
under the bridges: the state keys, then the encoders. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Serialize

open jam_block jam_block.serialize Bridge Bridge.Account Bridge.JamCollections Spec.StateSerialize

theorem ofNat_u8_cast_and (x : U32) :
    UInt8.ofNat (UScalar.cast .U8 (x &&& 255#u32)).val = UInt8.ofNat (x.val % 256) := by
  congr 1
  rw [UScalar.cast_val_eq]
  have h : x.val &&& 255 = x.val % 256 := Nat.and_two_pow_sub_one_eq_mod x.val 8
  simp [UScalar.val_and, h]

@[step] theorem key_of_index_spec (i : U8) : key_of_index i ⦃ k => key31 k = JAM.Trie.keyOfIndex i.val ⦄ := by
  unfold key_of_index
  step as ⟨k, hk⟩
  simp only [key31, keyOfIndex_eq]
  show (k.val.map _) = _
  rw [hk, Std.Array.set_val_eq, Std.Array.repeat_val]
  simp [List.replicate_succ]

theorem shr_val (x : U32) (n : Nat) (y : U32) (h : y.val = x.val >>> n) : y.val = x.val / 2 ^ n := by
  rw [h, Nat.shiftRight_eq_div_pow]

@[step] theorem key_of_service_spec (i : U8) (s : U32) :
    key_of_service i s ⦃ k => key31 k = JAM.Trie.keyOfService i.val s.val ⦄ := by
  unfold key_of_service
  step*
  simp only [key31, keyOfService_eq]
  show (k5.val.map _) = _
  simp only [k5_post, k4_post, k3_post, k2_post, k1_post, Std.Array.set_val_eq, Std.Array.repeat_val]
  have h1 : i1 = s &&& 255#u32 := UScalar.eq_of_val_eq i1_post
  have h4 : i4 = i3 &&& 255#u32 := UScalar.eq_of_val_eq i4_post
  have h7 : i7 = i6 &&& 255#u32 := UScalar.eq_of_val_eq i7_post
  have h10 : i10 = i9 &&& 255#u32 := UScalar.eq_of_val_eq i10_post
  have e1 : UInt8.ofNat i2.val = UInt8.ofNat (s.val % 256) := by rw [i2_post, h1]; exact ofNat_u8_cast_and s
  have e2 : UInt8.ofNat i5.val = UInt8.ofNat (s.val / 256 % 256) := by
    rw [i5_post, h4, ofNat_u8_cast_and, i3_post]; simp [Nat.shiftRight_eq_div_pow]
  have e3 : UInt8.ofNat i8.val = UInt8.ofNat (s.val / 256 / 256 % 256) := by
    rw [i8_post, h7, ofNat_u8_cast_and, i6_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e4 : UInt8.ofNat i11.val = UInt8.ofNat (s.val / 256 / 256 / 256 % 256) := by
    rw [i11_post, h10, ofNat_u8_cast_and, i9_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  simp [List.replicate_succ, e1, e2, e3, e4]

theorem key_of_service_hash_loop_spec (a : Std.Array U8 27#usize) (k : Std.Array U8 31#usize) (j : Usize)
    (hj4 : 4 ≤ j.val) (hj : j.val ≤ 27) :
    key_of_service_hash_loop a k j ⦃ r => r.val = k.val.take (4 + j.val) ++ a.val.drop j.val ⦄ := by
  unfold key_of_service_hash_loop
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    step as ⟨k1, hk1⟩
    step as ⟨j1, hj1⟩
    step with key_of_service_hash_loop_spec a k1 j1 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, hk1, Std.Array.set_val_eq, hj1, hi1, hx]
    have hk : k.val.length = 31 := by simp
    rw [show 4 + (j.val + 1) = (4 + j.val) + 1 by omega, List.take_succ_eq_append_getElem (by simp; scalar_tac)]
    rw [List.take_set_of_le (by omega), List.getElem_set_self]
    rw [List.drop_eq_getElem_cons (show j.val < a.val.length by simp; scalar_tac)]
    simp
  · simp only [WP.spec_ok]
    have : j.val = 27 := by scalar_tac
    rw [this, List.drop_eq_nil_of_le (by simp), List.append_nil, List.take_of_length_le (by simp)]
termination_by 27 - j.val
decreasing_by scalar_decr_tac

@[step] theorem key_of_service_hash_spec (s : U32) (a : jam_account.Key27) :
    key_of_service_hash s a ⦃ k => key31 k = JAM.Trie.keyOfServiceHash s.val (key27 a) ⦄ := by
  unfold key_of_service_hash
  step*
  have hl : (key27 a).length = 27 := by simp [key27]
  rw [keyOfServiceHash_eq _ _ (by omega)]
  step with key_of_service_hash_loop_spec a a1 4#usize (by simp) (by simp) as ⟨k8, k8_post⟩
  simp only [key31]
  show (k8.val.map _) = _
  rw [k8_post]
  simp only [a1_post, k7_post, k6_post, k5_post, k4_post, k3_post, k2_post, k1_post, Std.Array.set_val_eq,
    Std.Array.repeat_val]
  have h1 : i = s &&& 255#u32 := UScalar.eq_of_val_eq i_post
  have h4 : i4 = i3 &&& 255#u32 := UScalar.eq_of_val_eq i4_post
  have h8 : i8 = i7 &&& 255#u32 := UScalar.eq_of_val_eq i8_post
  have h12 : i12 = i11 &&& 255#u32 := UScalar.eq_of_val_eq i12_post
  have e1 : UInt8.ofNat i1.val = UInt8.ofNat (s.val % 256) := by rw [i1_post, h1]; exact ofNat_u8_cast_and s
  have e2 : UInt8.ofNat i5.val = UInt8.ofNat (s.val / 256 % 256) := by
    rw [i5_post, h4, ofNat_u8_cast_and, i3_post]; simp [Nat.shiftRight_eq_div_pow]
  have e3 : UInt8.ofNat i9.val = UInt8.ofNat (s.val / 256 / 256 % 256) := by
    rw [i9_post, h8, ofNat_u8_cast_and, i7_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e4 : UInt8.ofNat i13.val = UInt8.ofNat (s.val / 256 / 256 / 256 % 256) := by
    rw [i13_post, h12, ofNat_u8_cast_and, i11_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hd : (key27 a).drop 4 = (a.val.drop 4).map (fun b => UInt8.ofNat b.val) := by simp [key27, List.map_drop]
  rw [hd, List.take_of_length_le (l := (a.val.drop 4).map (fun b => UInt8.ofNat b.val)) (by simp)]
  simp [List.replicate_succ, e1, e2, e3, e4, i2_post, i6_post, i10_post, i14_post, key27, List.map_drop]
  rw [List.drop_eq_getElem_cons (by simp)]; simp

/-- The key of preimage `h` of service `s`: $C(s, \mathcal{E}_4(2^{32}-2) \frown h)$. -/
@[step] theorem key_of_preimage_spec {T : Type} (inst : jam_shuffle.Hasher T) (hH : HashRefines inst.hash256)
    (s : U32) (h : Std.Array U8 32#usize) :
    key_of_preimage inst s h ⦃ k =>
      key31 k = JAM.Trie.keyOfServiceData s.val (JAM.Codec.fixed 4 (2 ^ 32 - 2) ++ octets32 h) ⦄ := by
  unfold key_of_preimage
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize i1 (alloc.vec.Vec.new Std.U8) (by simp; scalar_tac)
    as ⟨m, hm⟩
  have hml : m.val.length = 4 := by
    have := congrArg List.length hm
    simpa [bytes, Spec.Codec.length_fixed] using this
  step with Refines.JamCodec.encode_hash_spec h m (by scalar_tac) as ⟨m1, hm1⟩
  step with Refines.JamAccount.state_key_hash_spec inst hH (alloc.vec.Vec.deref m1) as ⟨k, hk⟩
  step with key_of_service_hash_spec s k as ⟨r, hr⟩
  rw [hr, hk, keyOfServiceData_stateKeyHash]
  have hs : sbytes (alloc.vec.Vec.deref m1) = bytes m1 := by simp [sbytes, bytes, alloc.vec.Vec.deref]
  have hi1v : i1.val = 2 ^ 32 - 2 := by simp at hi; scalar_tac
  rw [hs, hm1, hm, hi1v, Spec.Codec.blob_eq]
  simp [bytes, octets32]

/-! ## The element encoders (`Component`) and the sequence loops -/

/-- A `Component` instance refines the element encoder `e` on elements satisfying `P`: each call
    appends exactly `e t`, given room in the buffer. -/
def CompRefines {T : Type} (inst : serialize.Component T) (P : T → Prop) (e : T → List UInt8) : Prop :=
  ∀ (t : T) (out : alloc.vec.Vec U8), P t → out.val.length + (e t).length ≤ Usize.max →
    inst.put t out ⦃ out' => bytes out' = bytes out ++ e t ⦄

theorem seq_length_cons {α : Type} (e : α → List UInt8) (x : α) (xs : List α) :
    (JAM.Codec.seq e (x :: xs)).length = (e x).length + (JAM.Codec.seq e xs).length := by
  rw [Spec.Codec.seq_cons, List.length_append]

theorem put_seq_loop_spec {T : Type} (inst : serialize.Component T) (P : T → Prop) (e : T → List UInt8)
    (he : CompRefines inst P e) (xs : Slice T) (out : alloc.vec.Vec U8) (i : Usize)
    (hP : ∀ x ∈ xs.val, P x)
    (hlen : out.val.length + (JAM.Codec.seq e (xs.val.drop i.val)).length ≤ Usize.max) :
    serialize.put_seq_loop inst xs out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq e (xs.val.drop i.val) ⦄ := by
  unfold serialize.put_seq_loop
  dsimp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨t, ht⟩
    simp only [← ht] at hlen ⊢
    have he1 := he t out (by rw [ht]; exact hP _ (List.getElem_mem _)) (by omega)
    step with he1 as ⟨out1, h1⟩
    have l1 := Refines.JamCodec.bytes_length_of h1
    step as ⟨i2, hi2⟩
    have h2 := put_seq_loop_spec inst P e he xs out1 i2 hP (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1, hi2, List.append_assoc]
  · have : xs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem put_seq_spec {T : Type} (inst : serialize.Component T) (P : T → Prop) (e : T → List UInt8)
    (he : CompRefines inst P e) (xs : Slice T) (out : alloc.vec.Vec U8) (hP : ∀ x ∈ xs.val, P x)
    (hlen : out.val.length + (JAM.Codec.seq e xs.val).length ≤ Usize.max) :
    serialize.put_seq inst xs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.seq e xs.val ⦄ := by
  have := put_seq_loop_spec inst P e he xs out 0#usize hP (by simpa using hlen)
  simpa using this

theorem put_var_seq_spec {T : Type} (inst : serialize.Component T) (P : T → Prop) (e : T → List UInt8)
    (he : CompRefines inst P e) (xs : Slice T) (out : alloc.vec.Vec U8) (hP : ∀ x ∈ xs.val, P x)
    (hlen : out.val.length + (JAM.Codec.varSeq e xs.val).length ≤ Usize.max) :
    serialize.put_var_seq inst xs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.varSeq e xs.val ⦄ := by
  unfold serialize.put_var_seq
  rw [Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = xs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Refines.JamCodec.slice_len_lt xs)
  have h1 := Refines.JamCodec.encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  rw [hi1] at h1post
  have hl1 := Refines.JamCodec.bytes_length_of h1post
  have h2 := put_seq_spec inst P e he xs out1 hP (by omega)
  step with h2 as ⟨out2, h2post⟩
  rw [h2post, h1post, List.append_assoc]

/-- A hash: its octets. -/
theorem hash_comp : CompRefines ArrayU832.Insts.Jam_blockSerializeComponent (fun _ => True) hashList := by
  intro h out _ hlen
  simp only [ArrayU832.Insts.Jam_blockSerializeComponent.put]
  have := Refines.JamCodec.encode_hash_spec h out (by simpa [hashList] using hlen)
  simpa [hashList, Spec.Codec.blob_eq] using this

/-- A validator key: its 336 octets. -/
theorem key336_comp : CompRefines ArrayU8336.Insts.Jam_blockSerializeComponent (fun _ => True)
    (fun k => k.val.map (fun b => UInt8.ofNat b.val)) := by
  intro k out _ hlen
  simp only [ArrayU8336.Insts.Jam_blockSerializeComponent.put]
  step as ⟨s, hs⟩
  have hsl : s.val = k.val := by rw [hs]; simp [Std.Array.to_slice]
  step with extend_from_slice_u8_spec out s (by simp at hlen; rw [hsl]; simpa using hlen) as ⟨v, hv⟩
  simp [hv, hsl]

/-- An authorizer pool: $\updownarrow \mathbf{h}$. -/
theorem pool_comp : CompRefines alloc.vec.VecArrayU832.Insts.Jam_blockSerializeComponent (fun _ => True)
    (fun v => JAM.Codec.varSeq hashList v.val) := by
  intro v out _ hlen
  simp only [alloc.vec.VecArrayU832.Insts.Jam_blockSerializeComponent.put]
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have := put_var_seq_spec _ _ _ hash_comp (alloc.vec.Vec.deref v) out (fun _ _ => trivial) (by rw [hd]; exact hlen)
  rw [hd] at this; exact this

/-- The invariant of an availability entry: its report's sets are sorted. -/
def AvailOk (o : Option jam_codec.AvailAssignment) : Prop := ∀ a, o = some a → ReportSorted a.guarantee.report

/-- An availability entry: $\text{¿}(g, \mathcal{E}_4(t))$. -/
theorem avail_comp : CompRefines core.option.OptionAvailAssignment.Insts.Jam_blockSerializeComponent AvailOk
    (fun o => JAM.Codec.opt (fun (a : JAM.AvailAssignment) => a.guarantee.encode ++ JAM.Codec.fixed 4 a.time)
      (o.map availAssignment)) := by
  intro o out hP hlen
  simp only [core.option.OptionAvailAssignment.Insts.Jam_blockSerializeComponent.put]
  cases o with
  | none =>
    simp only [Option.map_none, opt_none] at hlen ⊢
    step with alloc.vec.Vec.push_spec out 0#u8 (by simp at hlen; scalar_tac) as ⟨v, hv⟩
    simp [hv]
  | some a =>
    simp only [Option.map_some, opt_some, List.length_cons] at hlen ⊢
    step with alloc.vec.Vec.push_spec out 1#u8 (by scalar_tac) as ⟨v, hv⟩
    have hvl : v.val.length = out.val.length + 1 := by simp [hv]
    have h := Refines.JamCodec.availAssignment_encode_refines a (hP a rfl) v (by omega)
    step with h as ⟨w, hw⟩
    rw [hw]; simp [hv]

/-- An accumulation output: $\mathcal{E}_4(s) \frown h$. -/
theorem pair_comp : CompRefines PairU32ArrayU832.Insts.Jam_blockSerializeComponent (fun _ => True)
    (fun p => JAM.Codec.fixed 4 p.1.val ++ hashList p.2) := by
  rintro ⟨s, h⟩ out _ hlen
  simp only [PairU32ArrayU832.Insts.Jam_blockSerializeComponent.put]
  simp only [List.length_append, Spec.Codec.length_fixed] at hlen
  step as ⟨i, hi⟩
  have hiv : i.val = s.val := by rw [hi]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize i out (by simp; omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  step with Refines.JamCodec.encode_hash_spec h o1 (by simp [Spec.Codec.length_fixed] at l1; simp [hashList] at hlen; omega) as ⟨o2, h2⟩
  rw [h2, h1, hiv, Spec.Codec.blob_eq]; simp [hashList]

/-- $C(255, s)$: an account's information, `Serialize.accountInfo` of the bridged account. -/
@[step] theorem account_info_spec (a : jam_account.ServiceAccount) :
    account_info a ⦃ r => bytes r = JAM.Serialize.accountInfo (accountOf a) ⦄ := by
  unfold account_info
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  step with Refines.JamCodec.encode_nat_spec 0#u64 (alloc.vec.Vec.new Std.U8) (by simp; omega) as ⟨o0, h0⟩
  have l0 := Refines.JamCodec.bytes_length_of h0
  have n0 := Spec.Codec.length_nat_le 0
  replace l0 : o0.val.length ≤ 9 := by simp at l0; omega
  step with Refines.JamCodec.encode_hash_spec a.code_hash o0 (by omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  rw [Refines.JamCodec.blob_ablob_length] at l1
  step as ⟨c2, hc2⟩
  have ev2 : c2.val = a.supervisor.val := by rw [hc2]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c2 o1 (by simp; omega) as ⟨o2, h2⟩
  have l2 := Refines.JamCodec.bytes_length_of h2
  rw [Spec.Codec.length_fixed] at l2
  step as ⟨c3, hc3⟩
  have ev3 : c3.val = a.supervisor_created.val := by rw [hc3]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c3 o2 (by simp; omega) as ⟨o3, h3⟩
  have l3 := Refines.JamCodec.bytes_length_of h3
  rw [Spec.Codec.length_fixed] at l3
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.balance o3 (by simp; omega) as ⟨o4, h4⟩
  have l4 := Refines.JamCodec.bytes_length_of h4
  rw [Spec.Codec.length_fixed] at l4
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.supervisor_balance o4 (by simp; omega) as ⟨o5, h5⟩
  have l5 := Refines.JamCodec.bytes_length_of h5
  rw [Spec.Codec.length_fixed] at l5
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.min_acc_gas o5 (by simp; omega) as ⟨o6, h6⟩
  have l6 := Refines.JamCodec.bytes_length_of h6
  rw [Spec.Codec.length_fixed] at l6
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.min_memo_gas o6 (by simp; omega) as ⟨o7, h7⟩
  have l7 := Refines.JamCodec.bytes_length_of h7
  rw [Spec.Codec.length_fixed] at l7
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.octets o7 (by simp; omega) as ⟨o8, h8⟩
  have l8 := Refines.JamCodec.bytes_length_of h8
  rw [Spec.Codec.length_fixed] at l8
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.gratis o8 (by simp; omega) as ⟨o9, h9⟩
  have l9 := Refines.JamCodec.bytes_length_of h9
  rw [Spec.Codec.length_fixed] at l9
  step as ⟨c10, hc10⟩
  have ev10 : c10.val = a.items.val := by rw [hc10]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c10 o9 (by simp; omega) as ⟨o10, h10⟩
  have l10 := Refines.JamCodec.bytes_length_of h10
  rw [Spec.Codec.length_fixed] at l10
  step as ⟨c11, hc11⟩
  have ev11 : c11.val = a.created.val := by rw [hc11]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c11 o10 (by simp; omega) as ⟨o11, h11⟩
  have l11 := Refines.JamCodec.bytes_length_of h11
  rw [Spec.Codec.length_fixed] at l11
  step as ⟨c12, hc12⟩
  have ev12 : c12.val = a.last_acc.val := by rw [hc12]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c12 o11 (by simp; omega) as ⟨o12, h12⟩
  have l12 := Refines.JamCodec.bytes_length_of h12
  rw [Spec.Codec.length_fixed] at l12
  step as ⟨c13, hc13⟩
  have ev13 : c13.val = a.parent.val := by rw [hc13]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c13 o12 (by simp; omega) as ⟨o13, h13⟩
  rw [accountInfo_eq, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, ev2, ev3, ev10, ev11, ev12, ev13]
  simp [accountOf, Spec.Codec.blob_eq, octets32, ablob, List.append_assoc]

/-! ## The components -/

/-- $C(1)$: $\alpha$, each pool with its count. -/
theorem auth_pools_spec (a : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.seq (JAM.Codec.varSeq id) (a.val.map (·.val.map hashList))).length ≤
      Usize.max) :
    put_seq alloc.vec.VecArrayU832.Insts.Jam_blockSerializeComponent a out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq (JAM.Codec.varSeq id) (a.val.map (·.val.map hashList)) ⦄ := by
  have he : JAM.Codec.seq (JAM.Codec.varSeq id) (a.val.map (·.val.map hashList)) =
      JAM.Codec.seq (fun v => JAM.Codec.varSeq hashList v.val) a.val := by
    rw [seq_map_comp]; simp only [Spec.Codec.varSeq_map]
  rw [he] at hlen ⊢
  exact put_seq_spec _ _ _ pool_comp a out (fun _ _ => trivial) hlen

theorem auth_queue_loop_spec (q : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun v => JAM.Codec.seq hashList v.val) (q.val.drop i.val)).length ≤
      Usize.max) :
    encode_auth_queue_loop q out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq (fun v => JAM.Codec.seq hashList v.val) (q.val.drop i.val) ⦄ := by
  unfold encode_auth_queue_loop
  dsimp only
  split
  · have hi : i.val < q.val.length := by scalar_tac
    have hd : q.val.drop i.val = q.val[i.val] :: q.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    have h1 := put_seq_spec _ _ _ hash_comp (alloc.vec.Vec.deref v) out (fun _ _ => trivial)
      (by rw [hdv]; omega)
    rw [hdv] at h1
    step with h1 as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := auth_queue_loop_spec q out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : q.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by q.val.length - i.val
decreasing_by scalar_decr_tac

/-- $C(2)$: $\phi$, each queue without count. -/
theorem encode_auth_queue_spec (q : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.seq (JAM.Codec.seq id) (q.val.map (·.val.map hashList))).length ≤
      Usize.max) :
    encode_auth_queue q out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq (JAM.Codec.seq id) (q.val.map (·.val.map hashList)) ⦄ := by
  have he : JAM.Codec.seq (JAM.Codec.seq id) (q.val.map (·.val.map hashList)) =
      JAM.Codec.seq (fun v => JAM.Codec.seq hashList v.val) q.val := by
    rw [seq_map_comp]; simp only [seq_map_comp]; rfl
  rw [he] at hlen ⊢
  have := auth_queue_loop_spec q out 0#usize (by simpa using hlen)
  simpa [encode_auth_queue] using this

/-- A validator key's octets. -/
def key336 (k : Std.Array U8 336#usize) : List UInt8 := k.val.map (fun b => UInt8.ofNat b.val)

/-- $C(7)$–$C(9)$ and $\gamma_P$: $\updownarrow \mathbf{k}$. -/
theorem keys_spec (ks : Slice (Std.Array U8 336#usize)) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.keys (ks.val.map key336)).length ≤ Usize.max) :
    put_var_seq ArrayU8336.Insts.Jam_blockSerializeComponent ks out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Serialize.keys (ks.val.map key336) ⦄ := by
  rw [keys_eq, Spec.Codec.varSeq_map] at hlen ⊢
  exact put_var_seq_spec _ _ _ key336_comp ks out (fun _ _ => trivial) hlen

/-- A Rust hash set's elements are strictly ascending (established by `HashSet::from_sorted`). -/
def SetSorted (s : jam_codec.HashSet) : Prop := (s.val.map hashList).Pairwise (fun a b => compare a b = .lt)

/-- $\mathcal{E}(\updownarrow s)$ of a hash set. -/
@[step] theorem encode_hash_set_spec (s : jam_codec.HashSet) (hs : SetSorted s) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.hashSet (Bridge.hashSet s)).length ≤ Usize.max) :
    encode_hash_set s out ⦃ out' => bytes out' = bytes out ++ JAM.Serialize.hashSet (Bridge.hashSet s) ⦄ := by
  unfold encode_hash_set
  step with Refines.JamCodec.hashSet_as_slice_spec s hs as ⟨sl, hsl⟩
  rw [hashSet_eq, ← hsl, Spec.Codec.varSeq_map] at hlen ⊢
  exact put_var_seq_spec _ _ _ hash_comp sl out (fun _ _ => trivial) hlen

theorem accumulated_loop_spec (x : Slice jam_codec.HashSet) (hx : ∀ s ∈ x.val, SetSorted s)
    (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun s => JAM.Serialize.hashSet (Bridge.hashSet s))
      (x.val.drop i.val)).length ≤ Usize.max) :
    encode_accumulated_loop x out i ⦃ out' => bytes out' = bytes out ++
      JAM.Codec.seq (fun s => JAM.Serialize.hashSet (Bridge.hashSet s)) (x.val.drop i.val) ⦄ := by
  unfold encode_accumulated_loop
  dsimp only
  split
  · have hi : i.val < x.val.length := by scalar_tac
    have hd : x.val.drop i.val = x.val[i.val] :: x.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    have hsv : SetSorted v := by rw [hv]; exact hx _ (List.getElem_mem _)
    step with encode_hash_set_spec v hsv out (by omega) as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := accumulated_loop_spec x hx out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : x.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by x.val.length - i.val
decreasing_by scalar_decr_tac

/-- $C(15)$: $\xi$. -/
theorem encode_accumulated_spec (x : Slice jam_codec.HashSet) (hx : ∀ s ∈ x.val, SetSorted s)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.accumulated (x.val.map Bridge.hashSet)).length ≤ Usize.max) :
    encode_accumulated x out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Serialize.accumulated (x.val.map Bridge.hashSet) ⦄ := by
  rw [accumulated_eq, seq_map_comp] at hlen ⊢
  have := accumulated_loop_spec x hx out 0#usize (by simpa using hlen)
  simpa [encode_accumulated] using this

/-- $C(10)$: $\rho$. -/
theorem avail_spec (r : Slice (Option jam_codec.AvailAssignment)) (hr : RhoSorted r.val)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.avail (availAssignments r.val)).length ≤ Usize.max) :
    put_seq core.option.OptionAvailAssignment.Insts.Jam_blockSerializeComponent r out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Serialize.avail (availAssignments r.val) ⦄ := by
  rw [avail_eq, availAssignments, seq_map_comp] at hlen ⊢
  exact put_seq_spec _ _ _ avail_comp r out (fun o ho a hoa => hr o ho a hoa) hlen

/-- $C(16)$: $\theta$. -/
theorem last_acc_out_spec (t : Slice (Std.U32 × Std.Array U8 32#usize)) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.lastAccOut (t.val.map fun p => (p.1.val, hashList p.2))).length ≤
      Usize.max) :
    put_var_seq PairU32ArrayU832.Insts.Jam_blockSerializeComponent t out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Serialize.lastAccOut (t.val.map fun p => (p.1.val, hashList p.2)) ⦄ := by
  rw [lastAccOut_eq, Spec.Codec.varSeq_map_comp] at hlen ⊢
  exact put_var_seq_spec _ _ _ pair_comp t out (fun _ _ => trivial) hlen

/-- An always-accumulate entry's encoding. -/
def accEntryEnc (e : jam_collections.Entry Std.U32 Std.U64) : List UInt8 :=
  JAM.Codec.fixed 4 e.key.val ++ JAM.Codec.fixed 8 e.value.val

theorem privileges_loop_spec (out : alloc.vec.Vec U8) (z : Slice (jam_collections.Entry Std.U32 Std.U64))
    (j : Usize) (hlen : out.val.length + (JAM.Codec.seq accEntryEnc (z.val.drop j.val)).length ≤ Usize.max) :
    encode_privileges_loop out z j ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq accEntryEnc (z.val.drop j.val) ⦄ := by
  unfold encode_privileges_loop
  dsimp only
  split
  · have hi : j.val < z.val.length := by scalar_tac
    have hd : z.val.drop j.val = z.val[j.val] :: z.val.drop (j.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨e, he⟩
    simp only [← he] at hlen ⊢
    simp only [accEntryEnc, List.length_append, Spec.Codec.length_fixed] at hlen
    step as ⟨c, hc⟩
    have hcv : c.val = e.key.val := by rw [hc]; exact Refines.JamCodec.cast_u64_val _ (by decide)
    step with Refines.JamCodec.encode_fixed_spec 4#usize c out (by simp; omega) as ⟨o1, h1⟩
    have l1 := Refines.JamCodec.bytes_length_of h1
    rw [Spec.Codec.length_fixed] at l1
    step with Refines.JamCodec.encode_fixed_spec 8#usize e.value o1 (by simp; omega) as ⟨o2, h2⟩
    have l2 := Refines.JamCodec.bytes_length_of h2
    rw [Spec.Codec.length_fixed] at l2
    step as ⟨j1, hj1⟩
    have h3 := privileges_loop_spec o2 z j1 (by rw [hj1]; omega)
    step with h3 as ⟨o3, h3p⟩
    rw [h3p, h2, h1, hj1, hcv]
    simp [accEntryEnc, List.append_assoc]
  · have : z.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by z.val.length - j.val
decreasing_by scalar_decr_tac

/-- The bytes `encode_privileges` appends: `Serialize.privileges` of the bridged $\chi$. -/
def privilegesEnc (m : Nat) (a : List Nat) (d r : Nat) (z : Std.ExtTreeMap Nat Nat) : List UInt8 :=
  JAM.Codec.fixed 4 m ++ JAM.Codec.seq (JAM.Codec.fixed 4) a ++ JAM.Codec.fixed 4 d ++ JAM.Codec.fixed 4 r ++
    JAM.Codec.varSeq (fun (k, g) => JAM.Codec.fixed 4 k ++ JAM.Codec.fixed 8 g) z.toList

/-- $C(12)$: $\chi$. -/
theorem encode_privileges_spec (m : Std.U32) (a : Slice Std.U32) (d r : Std.U32)
    (z : jam_collections.SortedMap Std.U32 Std.U64) (hz : MapInv u32Nat z) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (privilegesEnc m.val (a.val.map (·.val)) d.val r.val
      (sortedMap u32Nat (fun g : Std.U64 => g.val) z)).length ≤ Usize.max) :
    encode_privileges m a d r z out ⦃ out' => bytes out' = bytes out ++
      privilegesEnc m.val (a.val.map (·.val)) d.val r.val (sortedMap u32Nat (fun g : Std.U64 => g.val) z) ⦄ := by
  unfold encode_privileges
  have hzl : (sortedMap u32Nat (fun g : Std.U64 => g.val) z).toList = z.val.map (entry u32Nat (fun g : Std.U64 => g.val)) :=
    sortedMap_toList _ _ z hz
  have hv : JAM.Codec.varSeq (fun (k, g) => JAM.Codec.fixed 4 k ++ JAM.Codec.fixed 8 g)
      (sortedMap u32Nat (fun g : Std.U64 => g.val) z).toList =
      JAM.Codec.nat z.val.length ++ JAM.Codec.seq accEntryEnc z.val := by
    rw [hzl, Spec.Codec.varSeq_map_comp, Spec.Codec.varSeq_eq]; rfl
  have hs : JAM.Codec.seq (JAM.Codec.fixed 4) (a.val.map (·.val)) =
      JAM.Codec.seq (fun x : Std.U32 => JAM.Codec.fixed 4 x.val) a.val := seq_map_comp _ _ _
  simp only [privilegesEnc, hv, hs, List.length_append, Spec.Codec.length_fixed] at hlen ⊢
  step as ⟨c0, hc0⟩
  have e0 : c0.val = m.val := by rw [hc0]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c0 out (by simp; omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  rw [Spec.Codec.length_fixed] at l1
  have h2 := Refines.JamCodec.encode_seq_spec _ _ Refines.JamCodec.u32_encode_refines a o1 (by omega)
  step with h2 as ⟨o2, h2p⟩
  have l2 := Refines.JamCodec.bytes_length_of h2p
  step as ⟨c1, hc1⟩
  have e1 : c1.val = d.val := by rw [hc1]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c1 o2 (by simp; omega) as ⟨o3, h3⟩
  have l3 := Refines.JamCodec.bytes_length_of h3
  rw [Spec.Codec.length_fixed] at l3
  step as ⟨c2, hc2⟩
  have e2 : c2.val = r.val := by rw [hc2]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c2 o3 (by simp; omega) as ⟨o4, h4⟩
  have l4 := Refines.JamCodec.bytes_length_of h4
  rw [Spec.Codec.length_fixed] at l4
  have has : jam_collections.SortedMap.as_slice jam_collections.U32.Insts.Jam_collectionsKey z =
      ok (alloc.vec.Vec.deref z) := rfl
  have hdz : (alloc.vec.Vec.deref z).val = z.val := by simp [alloc.vec.Vec.deref]
  simp only [has, bind_ok]
  step as ⟨n, hn⟩
  have hnv : n.val = z.val.length := by
    have hlt : z.val.length < 2 ^ 64 := by
      have := Refines.JamCodec.slice_len_lt (alloc.vec.Vec.deref z); rwa [hdz] at this
    rw [hn, UScalar.cast_val_eq, Slice.len_val]
    show (alloc.vec.Vec.deref z).val.length % _ = _
    rw [hdz]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
  have h5 := Refines.JamCodec.encode_nat_spec_fit n o4 (by rw [hnv]; omega)
  step with h5 as ⟨o5, h5p⟩
  have l5 := Refines.JamCodec.bytes_length_of h5p
  have h6 := privileges_loop_spec o5 (alloc.vec.Vec.deref z) 0#usize
    (by have h0 : (0#usize).val = 0 := rfl; rw [h0, List.drop_zero, hdz]; rw [hnv] at l5; omega)
  step with h6 as ⟨o6, h6p⟩
  rw [h6p, h5p, h4, h3, h2p, h1, hnv, e0, e1, e2]
  simp [hdz, List.append_assoc]

end Refines.JamBlock.Serialize
