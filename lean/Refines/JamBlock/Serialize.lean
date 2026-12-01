import Generated.JamBlock.Funs
import Bridge.JamBlockSerialize
import Spec.StateSerialize
import Refines.JamCodec
import Refines.JamAccount
import Refines.JamCollections
import Bridge.JamAssurances
import Bridge.JamStatistics
import Refines.JamTrie
import Bridge.JamAccumulation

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
@[step] theorem key_of_preimage_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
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

/-! ## $C(3)$, $C(5)$, $C(13)$: recent history, disputes, statistics records -/

theorem valRecord_vrec (r : jam_statistics.ValidatorRecord) : JAM.Serialize.valRecord (vrec r) =
    JAM.Codec.nat r.blocks.val ++ JAM.Codec.nat r.tickets.val ++ JAM.Codec.nat r.preimages.val ++
      JAM.Codec.nat r.preimages_size.val ++ JAM.Codec.nat r.guarantees.val ++ JAM.Codec.nat r.assurances.val := by
  simp [valRecord_eq, vrec, List.append_assoc]

theorem coreRecord_crec (r : jam_statistics.CoreRecord) : JAM.Serialize.coreRecord (crec r) =
    JAM.Codec.nat r.da_load.val ++ JAM.Codec.nat r.popularity.val ++ JAM.Codec.nat r.imports.val ++
      JAM.Codec.nat r.xt_count.val ++ JAM.Codec.nat r.xt_size.val ++ JAM.Codec.nat r.exports.val ++
      JAM.Codec.nat r.bundle_len.val ++ JAM.Codec.nat r.gas_used.val := by
  simp [coreRecord_eq, crec, List.append_assoc]

/-- A validator record. -/
@[step] theorem encode_val_record_spec (r : jam_statistics.ValidatorRecord) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.valRecord (vrec r)).length ≤ Usize.max) :
    encode_val_record r out ⦃ out' => bytes out' = bytes out ++ JAM.Serialize.valRecord (vrec r) ⦄ := by
  unfold encode_val_record
  simp only [valRecord_vrec, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at hlen ⊢
  have h1 := Refines.JamCodec.encode_nat_spec_fit r.blocks out (by omega)
  step with h1 as ⟨o1, p1⟩
  have l1 := Refines.JamCodec.bytes_length_of p1
  have h2 := Refines.JamCodec.encode_nat_spec_fit r.tickets o1 (by simp only [l1]; omega)
  step with h2 as ⟨o2, p2⟩
  have l2 := Refines.JamCodec.bytes_length_of p2
  have h3 := Refines.JamCodec.encode_nat_spec_fit r.preimages o2 (by simp only [l2]; omega)
  step with h3 as ⟨o3, p3⟩
  have l3 := Refines.JamCodec.bytes_length_of p3
  have h4 := Refines.JamCodec.encode_nat_spec_fit r.preimages_size o3 (by simp only [l3]; omega)
  step with h4 as ⟨o4, p4⟩
  have l4 := Refines.JamCodec.bytes_length_of p4
  have h5 := Refines.JamCodec.encode_nat_spec_fit r.guarantees o4 (by simp only [l4]; omega)
  step with h5 as ⟨o5, p5⟩
  have l5 := Refines.JamCodec.bytes_length_of p5
  have h6 := Refines.JamCodec.encode_nat_spec_fit r.assurances o5 (by simp only [l5]; omega)
  step with h6 as ⟨o6, p6⟩
  have l6 := Refines.JamCodec.bytes_length_of p6
  rw [p6, p5, p4, p3, p2, p1]
  simp [List.append_assoc]

/-- A core record. -/
@[step] theorem encode_core_record_spec (r : jam_statistics.CoreRecord) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.coreRecord (crec r)).length ≤ Usize.max) :
    encode_core_record r out ⦃ out' => bytes out' = bytes out ++ JAM.Serialize.coreRecord (crec r) ⦄ := by
  unfold encode_core_record
  simp only [coreRecord_crec, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at hlen ⊢
  have h1 := Refines.JamCodec.encode_nat_spec_fit r.da_load out (by omega)
  step with h1 as ⟨o1, p1⟩
  have l1 := Refines.JamCodec.bytes_length_of p1
  have h2 := Refines.JamCodec.encode_nat_spec_fit r.popularity o1 (by simp only [l1]; omega)
  step with h2 as ⟨o2, p2⟩
  have l2 := Refines.JamCodec.bytes_length_of p2
  have h3 := Refines.JamCodec.encode_nat_spec_fit r.imports o2 (by simp only [l2]; omega)
  step with h3 as ⟨o3, p3⟩
  have l3 := Refines.JamCodec.bytes_length_of p3
  have h4 := Refines.JamCodec.encode_nat_spec_fit r.xt_count o3 (by simp only [l3]; omega)
  step with h4 as ⟨o4, p4⟩
  have l4 := Refines.JamCodec.bytes_length_of p4
  have h5 := Refines.JamCodec.encode_nat_spec_fit r.xt_size o4 (by simp only [l4]; omega)
  step with h5 as ⟨o5, p5⟩
  have l5 := Refines.JamCodec.bytes_length_of p5
  have h6 := Refines.JamCodec.encode_nat_spec_fit r.exports o5 (by simp only [l5]; omega)
  step with h6 as ⟨o6, p6⟩
  have l6 := Refines.JamCodec.bytes_length_of p6
  have h7 := Refines.JamCodec.encode_nat_spec_fit r.bundle_len o6 (by simp only [l6]; omega)
  step with h7 as ⟨o7, p7⟩
  have l7 := Refines.JamCodec.bytes_length_of p7
  have h8 := Refines.JamCodec.encode_nat_spec_fit r.gas_used o7 (by simp only [l7]; omega)
  step with h8 as ⟨o8, p8⟩
  have l8 := Refines.JamCodec.bytes_length_of p8
  rw [p8, p7, p6, p5, p4, p3, p2, p1]
  simp [List.append_assoc]

theorem val_records_loop_spec (rs : Slice jam_statistics.ValidatorRecord) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun r => JAM.Serialize.valRecord (vrec r)) (rs.val.drop i.val)).length ≤ Usize.max) :
    encode_val_records_loop rs out i ⦃ out' => bytes out' = bytes out ++ JAM.Codec.seq (fun r => JAM.Serialize.valRecord (vrec r)) (rs.val.drop i.val) ⦄ := by
  unfold encode_val_records_loop
  dsimp only
  split
  · have hi : i.val < rs.val.length := by scalar_tac
    have hd : rs.val.drop i.val = rs.val[i.val] :: rs.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    step with encode_val_record_spec v out (by omega) as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := val_records_loop_spec rs out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : rs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by rs.val.length - i.val
decreasing_by scalar_decr_tac

/-- $\updownarrow \pi_V$, $\updownarrow \pi_L$. -/
theorem encode_val_records_spec (rs : Slice jam_statistics.ValidatorRecord) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq JAM.Serialize.valRecord (rs.val.map vrec)).length ≤ Usize.max) :
    encode_val_records rs out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.varSeq JAM.Serialize.valRecord (rs.val.map vrec) ⦄ := by
  unfold encode_val_records
  rw [Spec.Codec.varSeq_map_comp, Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = rs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Refines.JamCodec.slice_len_lt rs)
  have h1 := Refines.JamCodec.encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  rw [hi1] at h1post
  have hl1 := Refines.JamCodec.bytes_length_of h1post
  have h2 := val_records_loop_spec rs out1 0#usize (by simpa using (show _ ≤ _ by omega))
  step with h2 as ⟨out2, h2post⟩
  rw [h2post, h1post, List.append_assoc]
  simp

theorem core_records_loop_spec (rs : Slice jam_statistics.CoreRecord) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun r => JAM.Serialize.coreRecord (crec r)) (rs.val.drop i.val)).length ≤ Usize.max) :
    encode_core_records_loop rs out i ⦃ out' => bytes out' = bytes out ++ JAM.Codec.seq (fun r => JAM.Serialize.coreRecord (crec r)) (rs.val.drop i.val) ⦄ := by
  unfold encode_core_records_loop
  dsimp only
  split
  · have hi : i.val < rs.val.length := by scalar_tac
    have hd : rs.val.drop i.val = rs.val[i.val] :: rs.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    step with encode_core_record_spec v out (by omega) as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := core_records_loop_spec rs out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : rs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by rs.val.length - i.val
decreasing_by scalar_decr_tac

/-- $\pi_C$. -/
theorem encode_core_records_spec (rs : Slice jam_statistics.CoreRecord) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.seq JAM.Serialize.coreRecord (rs.val.map crec)).length ≤ Usize.max) :
    encode_core_records rs out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq JAM.Serialize.coreRecord (rs.val.map crec) ⦄ := by
  rw [seq_map_comp] at hlen ⊢
  have := core_records_loop_spec rs out 0#usize (by simpa using hlen)
  simpa [encode_core_records] using this

/-- $\mathcal{E}(\updownarrow s)$ of a jam-collections set of hashes. -/
@[step] theorem encode_sorted_hashes_spec (s : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hs : SetInv octets32 s) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.hashSet (sortedSet octets32 s)).length ≤ Usize.max) :
    encode_sorted_hashes s out ⦃ out' => bytes out' = bytes out ++ JAM.Serialize.hashSet (sortedSet octets32 s) ⦄ := by
  unfold encode_sorted_hashes
  step with Refines.JamCollections.sortedSet_as_slice_spec _ octets32 s hs as ⟨sl, hsl⟩
  have hh : sl.val.map hashList = sl.val.map octets32 := by simp [hashList, octets32]
  rw [hashSet_eq, ← hsl, ← hh, Spec.Codec.varSeq_map] at hlen ⊢
  exact put_var_seq_spec _ _ _ hash_comp sl out (fun _ _ => trivial) hlen

/-- $C(5)$: $\psi$. -/
theorem encode_disputes_spec (g b w o : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hg : SetInv octets32 g) (hb : SetInv octets32 b) (hw : SetInv octets32 w) (ho : SetInv octets32 o)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.disputes ⟨sortedSet octets32 g, sortedSet octets32 b,
      sortedSet octets32 w, sortedSet octets32 o⟩).length ≤ Usize.max) :
    encode_disputes g b w o out ⦃ out' => bytes out' = bytes out ++
      JAM.Serialize.disputes ⟨sortedSet octets32 g, sortedSet octets32 b, sortedSet octets32 w,
        sortedSet octets32 o⟩ ⦄ := by
  unfold encode_disputes
  rw [disputes_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step with encode_sorted_hashes_spec g hg out (by omega) as ⟨o1, p1⟩
  have l1 := Refines.JamCodec.bytes_length_of p1
  step with encode_sorted_hashes_spec b hb o1 (by omega) as ⟨o2, p2⟩
  have l2 := Refines.JamCodec.bytes_length_of p2
  step with encode_sorted_hashes_spec w hw o2 (by omega) as ⟨o3, p3⟩
  have l3 := Refines.JamCodec.bytes_length_of p3
  step with encode_sorted_hashes_spec o ho o3 (by omega) as ⟨o4, p4⟩
  rw [p4, p3, p2, p1]
  simp [List.append_assoc]

/-- One entry of $\beta_H$'s encoding (jam-lean `Serialize.recent`'s element encoder). -/
def recentEnc (b : JAM.RecentBlock) : List UInt8 :=
  b.headerHash ++ b.accRoot ++ b.stateRoot ++ JAM.Codec.fixed 4 b.slot ++ JAM.Codec.varHashDict b.reported

/-- A reported-package pair's encoding. -/
def pairEnc (e : jam_collections.Entry (Std.Array U8 32#usize) (Std.Array U8 32#usize)) : List UInt8 :=
  hashList e.key ++ hashList e.value

theorem recent_block_loop_spec (out : alloc.vec.Vec U8)
    (z : Slice (jam_collections.Entry (Std.Array U8 32#usize) (Std.Array U8 32#usize))) (j : Usize)
    (hlen : out.val.length + (JAM.Codec.seq pairEnc (z.val.drop j.val)).length ≤ Usize.max) :
    encode_recent_block_loop out z j ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq pairEnc (z.val.drop j.val) ⦄ := by
  unfold encode_recent_block_loop
  dsimp only
  split
  · have hi : j.val < z.val.length := by scalar_tac
    have hd : z.val.drop j.val = z.val[j.val] :: z.val.drop (j.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨e, he⟩
    simp only [← he] at hlen ⊢
    simp only [pairEnc, List.length_append, hashList, ablob_toList, List.length_map] at hlen
    have k1 : e.key.val.length = 32 := by simp
    have k2 : e.value.val.length = 32 := by simp
    step with Refines.JamCodec.encode_hash_spec e.key out (by omega) as ⟨o1, h1⟩
    have l1 := Refines.JamCodec.bytes_length_of h1
    rw [Refines.JamCodec.blob_ablob_length] at l1
    step with Refines.JamCodec.encode_hash_spec e.value o1 (by omega) as ⟨o2, h2⟩
    have l2 := Refines.JamCodec.bytes_length_of h2
    rw [Refines.JamCodec.blob_ablob_length] at l2
    step as ⟨j1, hj1⟩
    have h3 := recent_block_loop_spec o2 z j1 (by rw [hj1]; omega)
    step with h3 as ⟨o3, h3p⟩
    rw [h3p, h2, h1, hj1]
    simp [pairEnc, Spec.Codec.blob_eq, hashList, List.append_assoc]
  · have : z.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by z.val.length - j.val
decreasing_by scalar_decr_tac

/-- One entry of $\beta_H$. -/
@[step] theorem encode_recent_block_spec (b : jam_codec.RecentBlock) (hb : MapInv octets32 b.reported)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (recentEnc (recentBlock b)).length ≤ Usize.max) :
    encode_recent_block b out ⦃ out' => bytes out' = bytes out ++ recentEnc (recentBlock b) ⦄ := by
  unfold encode_recent_block
  have hzl : (sortedMap octets32 octets32 b.reported).toList = b.reported.val.map (entry octets32 octets32) :=
    sortedMap_toList _ _ _ hb
  have hv : JAM.Codec.varHashDict (sortedMap octets32 octets32 b.reported) =
      JAM.Codec.nat b.reported.val.length ++ JAM.Codec.seq pairEnc b.reported.val := by
    rw [JAM.Codec.varHashDict, hzl, Spec.Codec.varSeq_map_comp, Spec.Codec.varSeq_eq]
    congr 2
    funext x
    simp [pairEnc, entry, hashList, octets32]
  have h32 : ∀ h : Std.Array U8 32#usize, (hashList h).length = 32 := fun h => by simp [hashList]
  simp only [recentEnc, recentBlock, hv, List.length_append, Spec.Codec.length_fixed, h32] at hlen ⊢
  step with Refines.JamCodec.encode_hash_spec b.header_hash out (by omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  rw [Refines.JamCodec.blob_ablob_length] at l1
  step with Refines.JamCodec.encode_hash_spec b.acc_root o1 (by omega) as ⟨o2, h2⟩
  have l2 := Refines.JamCodec.bytes_length_of h2
  rw [Refines.JamCodec.blob_ablob_length] at l2
  step with Refines.JamCodec.encode_hash_spec b.state_root o2 (by omega) as ⟨o3, h3⟩
  have l3 := Refines.JamCodec.bytes_length_of h3
  rw [Refines.JamCodec.blob_ablob_length] at l3
  step as ⟨c, hc⟩
  have ec : c.val = b.slot.val := by rw [hc]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize c o3 (by simp; omega) as ⟨o4, h4⟩
  have l4 := Refines.JamCodec.bytes_length_of h4
  rw [Spec.Codec.length_fixed] at l4
  have has : jam_collections.SortedMap.as_slice jam_collections.ArrayU832.Insts.Jam_collectionsKey b.reported =
      ok (alloc.vec.Vec.deref b.reported) := rfl
  have hdz : (alloc.vec.Vec.deref b.reported).val = b.reported.val := by simp [alloc.vec.Vec.deref]
  simp only [has, bind_ok]
  step as ⟨n, hn⟩
  have hnv : n.val = b.reported.val.length := by
    have hlt : b.reported.val.length < 2 ^ 64 := by
      have := Refines.JamCodec.slice_len_lt (alloc.vec.Vec.deref b.reported); rwa [hdz] at this
    rw [hn, UScalar.cast_val_eq, Slice.len_val]
    show (alloc.vec.Vec.deref b.reported).val.length % _ = _
    rw [hdz]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
  have h5 := Refines.JamCodec.encode_nat_spec_fit n o4 (by rw [hnv]; omega)
  step with h5 as ⟨o5, h5p⟩
  have l5 := Refines.JamCodec.bytes_length_of h5p
  have h6 := recent_block_loop_spec o5 (alloc.vec.Vec.deref b.reported) 0#usize
    (by have h0 : (0#usize).val = 0 := rfl; rw [h0, List.drop_zero, hdz]; rw [hnv] at l5; omega)
  step with h6 as ⟨o6, h6p⟩
  rw [h6p, h5p, h4, h3, h2, h1, hnv, ec]
  simp [hdz, Spec.Codec.blob_eq, hashList, List.append_assoc]

/-- The map invariant of a recent block's reported packages. -/
def RecentOk (b : jam_codec.RecentBlock) : Prop := MapInv octets32 b.reported

theorem recent_history_loop_spec (h : Slice jam_codec.RecentBlock) (hP : ∀ x ∈ h.val, RecentOk x)
    (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun b => recentEnc (recentBlock b)) (h.val.drop i.val)).length ≤
      Usize.max) :
    encode_recent_history_loop h out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq (fun b => recentEnc (recentBlock b)) (h.val.drop i.val) ⦄ := by
  unfold encode_recent_history_loop
  dsimp only
  split
  · have hi : i.val < h.val.length := by scalar_tac
    have hd : h.val.drop i.val = h.val[i.val] :: h.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    have hpx : RecentOk v := by rw [hv]; exact hP _ (List.getElem_mem _)
    step with encode_recent_block_spec v hpx out (by omega) as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := recent_history_loop_spec h hP out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : h.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by h.val.length - i.val
decreasing_by scalar_decr_tac

/-- $C(3)$'s first part, $\updownarrow \beta_H$. -/
theorem encode_recent_history_spec (h : Slice jam_codec.RecentBlock) (hP : ∀ x ∈ h.val, RecentOk x)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq recentEnc (h.val.map recentBlock)).length ≤ Usize.max) :
    encode_recent_history h out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.varSeq recentEnc (h.val.map recentBlock) ⦄ := by
  unfold encode_recent_history
  rw [Spec.Codec.varSeq_map_comp, Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = h.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Refines.JamCodec.slice_len_lt h)
  have h1 := Refines.JamCodec.encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  rw [hi1] at h1post
  have hl1 := Refines.JamCodec.bytes_length_of h1post
  have h2 := recent_history_loop_spec h hP out1 0#usize (by simpa using (show _ ≤ _ by omega))
  step with h2 as ⟨out2, h2post⟩
  rw [h2post, h1post, List.append_assoc]
  simp

/-! ## The state root $M_\sigma$ of a serialized dictionary -/

/-- Cloning a `Vec<u8>` returns it unchanged. -/
theorem vec_u8_clone_spec (x : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 x ⦃ y => y = x ⦄ := by
  have h := Slice.clone_spec (clone := (core.clone.CloneU8).clone) (s := x.slice)
    (fun y _ => by simp [liftFun1])
  simp only [alloc.vec.CloneVec.clone]
  exact WP.spec_bind h (fun s' hs' => by subst hs'; simp)

/-- A dictionary entry as jam-trie's pair. -/
def kvOf (e : jam_collections.Entry Key31 (alloc.vec.Vec U8)) : Refines.JamTrie.Entry := (e.key, e.value)

theorem dict_entries_loop_spec (s : Slice (jam_collections.Entry Key31 (alloc.vec.Vec U8)))
    (out : alloc.vec.Vec Refines.JamTrie.Entry) (i : Usize)
    (hcap : out.val.length + (s.val.length - i.val) ≤ Usize.max) :
    dict_entries_loop s out i ⦃ r => r.val = out.val ++ (s.val.drop i.val).map kvOf ⦄ := by
  unfold dict_entries_loop
  dsimp only
  split
  · have hi : i.val < s.val.length := by scalar_tac
    step as ⟨e, he⟩
    step with vec_u8_clone_spec e.value as ⟨v, hv⟩
    step with alloc.vec.Vec.push_spec out (e.key, v) (by scalar_tac) as ⟨o1, ho1⟩
    step as ⟨i2, hi2⟩
    have h2 := dict_entries_loop_spec s o1 i2 (by simp [ho1, hi2]; omega)
    step with h2 as ⟨o2, ho2⟩
    subst hv
    subst he
    rw [ho2, ho1, hi2, List.drop_eq_getElem_cons hi, List.map_cons, List.append_assoc]
    rfl
  · have : s.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]
termination_by s.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem dict_entries_spec (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) :
    dict_entries d ⦃ r => r.val = d.val.map kvOf ⦄ := by
  unfold dict_entries
  have has : jam_collections.SortedMap.as_slice Key31.Insts.Jam_collectionsKey d =
      ok (alloc.vec.Vec.deref d) := rfl
  have hdz : (alloc.vec.Vec.deref d).val = d.val := by simp [alloc.vec.Vec.deref]
  simp only [has, bind_ok]
  have h := dict_entries_loop_spec (alloc.vec.Vec.deref d) (alloc.vec.Vec.new _) 0#usize
    (by simp [hdz])
  apply WP.spec_mono h
  intro r hr
  rw [hr]
  simp [hdz]

/-- $M_\sigma$ of a serialized state: for a `Blake2b256` instance refining Blake2b-256 and a dictionary whose keys
    are strictly ascending (`MapInv`, kept by every `SortedMap` operation), `dict_root` is
    jam-lean's `Trie.root` of the bridged dictionary. -/
theorem dict_root_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) (hd : MapInv key31 d) :
    dict_root inst d ⦃ r => octets r.val = JAM.Trie.root (sortedMap key31 bytes d) ⦄ := by
  unfold dict_root
  step as ⟨v, hv⟩
  have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hmap : (alloc.vec.Vec.deref v).val.map Refines.JamTrie.entry = d.val.map (entry key31 bytes) := by
    rw [hdv, hv, List.map_map]
    apply List.map_congr_left
    intro e _
    simp [kvOf, Refines.JamTrie.entry, entry, key31, bytes, octets]
  have hasc : Refines.JamTrie.KeysAscending (alloc.vec.Vec.deref v).val := by
    unfold Refines.JamTrie.KeysAscending
    rw [hmap]
    have := hd
    unfold MapInv Spec.Collections.Asc at this
    rw [← map_entry_fst key31 bytes] at this
    exact List.pairwise_map.mp this |> List.pairwise_map.mpr |> fun h => by
      simpa [List.pairwise_map] using h
  have h := Refines.JamTrie.root_dict_spec inst hH (alloc.vec.Vec.deref v) hasc
  rw [hmap] at h
  exact h

/-! ## The `Key31` order -/

theorem key31_length (a : Key31) : (key31 a).length = 31 := by
  simp [key31]

theorem key31_drop (a : Key31) (i : Nat) (h : i < 31) :
    (key31 a).drop i = UInt8.ofNat ((show Std.Array U8 31#usize from a).val[i]'(by simpa using h)).val ::
      (key31 a).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [key31_length]; exact h)]
  simp [key31]

theorem key31_key_cmp_loop_spec (a b : Key31) (i : Usize) (hi : i.val ≤ 31) :
    Key31.Insts.Jam_collectionsKey.key_cmp_loop a b i ⦃ o =>
      o = compare ((key31 a).drop i.val) ((key31 b).drop i.val) ⦄ := by
  unfold Key31.Insts.Jam_collectionsKey.key_cmp_loop
  step*
  · have h : i.val < 31 := by scalar_tac
    have hl : i1.val < i2.val := by assumption
    rw [key31_drop a _ h, key31_drop b _ h, Refines.JamCollections.compare_cons, Refines.JamCollections.u8_compare,
      ← i1_post, ← i2_post, Nat.compare_eq_lt.mpr hl]
    rfl
  · have h : i.val < 31 := by scalar_tac
    have hne : i1 ≠ i2 := by simpa using ‹(i1 != i2) = true›
    have hne' : i1.val ≠ i2.val := fun e => hne (UScalar.eq_of_val_eq e)
    have hl : ¬ i1.val < i2.val := by assumption
    rw [key31_drop a _ h, key31_drop b _ h, Refines.JamCollections.compare_cons, Refines.JamCollections.u8_compare,
      ← i1_post, ← i2_post, Nat.compare_eq_gt.mpr (by omega)]
    rfl
  · have h : i.val < 31 := by scalar_tac
    have he : i1 = i2 := UScalar.eq_of_val_eq (by simpa using ‹¬(i1 != i2) = true›)
    rw [o_post, i3_post, key31_drop a _ h, key31_drop b _ h, Refines.JamCollections.compare_cons,
      Refines.JamCollections.u8_compare, ← i1_post, ← i2_post, he]
    simp
  · have h : i.val = 31 := by scalar_tac
    rw [h]
    simp [key31]
termination_by 31 - i.val
decreasing_by scalar_decr_tac

/-- State keys: Rust's comparison is `compare` on octet sequences (lexicographic), so a
    `SortedMap<Key31, _>` is ordered as jam-lean's dictionary of state keys. -/
theorem key31_keyRefines : Refines.JamCollections.KeyRefines Key31.Insts.Jam_collectionsKey key31 := by
  intro a b
  have := key31_key_cmp_loop_spec a b 0#usize (by simp)
  simpa [Key31.Insts.Jam_collectionsKey, Key31.Insts.Jam_collectionsKey.key_cmp] using this

/-! ## Inserting an account's pairs -/

/-- Inserting a list of pairs, in order, into a dictionary (what `ofList` does from the empty one). -/
def insAll (m : Std.ExtTreeMap (List UInt8) (List UInt8) compare) (l : List (List UInt8 × List UInt8)) :
    Std.ExtTreeMap (List UInt8) (List UInt8) compare :=
  l.foldl (fun m p => m.insert p.1 p.2) m

theorem insAll_nil (m : Std.ExtTreeMap (List UInt8) (List UInt8) compare) : insAll m [] = m := rfl
theorem insAll_cons (m : Std.ExtTreeMap (List UInt8) (List UInt8) compare) (p) (l) :
    insAll m (p :: l) = insAll (m.insert p.1 p.2) l := rfl
theorem insAll_append (m : Std.ExtTreeMap (List UInt8) (List UInt8) compare) (l l') :
    insAll m (l ++ l') = insAll (insAll m l) l' := by simp [insAll, List.foldl_append]

/-- A state dictionary's length is the size of the jam-lean dictionary it reads as. -/
theorem dict_len (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) (hd : MapInv key31 d) :
    d.val.length = (sortedMap key31 bytes d).size := by
  rw [← Std.ExtTreeMap.length_toList, sortedMap_toList _ _ d hd, List.length_map]

/-- One insertion into a state dictionary. -/
theorem dict_insert_spec (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) (k : Key31)
    (v : alloc.vec.Vec U8) (hd : MapInv key31 d) (hcap : d.val.length < Usize.max) :
    jam_collections.SortedMap.insert Key31.Insts.Jam_collectionsKey d k v ⦃ d' =>
      sortedMap key31 bytes d' = (sortedMap key31 bytes d).insert (key31 k) (bytes v) ∧ MapInv key31 d' ∧
      d'.val.length ≤ d.val.length + 1 ⦄ := by
  have h := Refines.JamCollections.sortedMap_insert_spec _ key31 bytes key31_keyRefines d k v hd hcap
  apply WP.spec_mono h
  rintro d' ⟨h1, h2⟩
  refine ⟨h1, h2, ?_⟩
  rw [dict_len d' h2, dict_len d hd, h1]
  exact Std.ExtTreeMap.size_insert_le

theorem put_account_loop0_spec (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) (s : U32)
    (e : Slice (jam_collections.Entry jam_account.Key27 (alloc.vec.Vec U8))) (i : Usize)
    (hd : MapInv key31 d) (hcap : d.val.length + (e.val.length - i.val) ≤ Usize.max) :
    put_account_loop0 d s e i ⦃ d' => MapInv key31 d' ∧
      sortedMap key31 bytes d' = insAll (sortedMap key31 bytes d)
        ((e.val.drop i.val).map fun x => (JAM.Trie.keyOfServiceHash s.val (key27 x.key), bytes x.value)) ∧
      d'.val.length ≤ d.val.length + (e.val.length - i.val) ⦄ := by
  unfold put_account_loop0
  dsimp only
  split
  · have hi : i.val < e.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step with key_of_service_hash_spec s x.key as ⟨k, hk⟩
    step with vec_u8_clone_spec x.value as ⟨v, hv⟩
    step with dict_insert_spec d k v hd (by omega) as ⟨d1, h1, h1i, h1l⟩
    step as ⟨i2, hi2⟩
    have h2 := put_account_loop0_spec d1 s e i2 h1i (by rw [hi2]; omega)
    step with h2 as ⟨d2, h2i, h2e, h2l⟩
    refine ⟨h2i, ?_, by rw [hi2] at h2l; omega⟩
    rw [h2e, h1, hi2, List.drop_eq_getElem_cons hi, List.map_cons, insAll_cons, hk, hv, ← hx]
  · have : e.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, insAll_nil, hd]
termination_by e.val.length - i.val
decreasing_by scalar_decr_tac

theorem put_account_loop1_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) (s : U32)
    (p : Slice (jam_collections.Entry (Std.Array U8 32#usize) (alloc.vec.Vec U8))) (j : Usize)
    (hd : MapInv key31 d) (hcap : d.val.length + (p.val.length - j.val) ≤ Usize.max) :
    put_account_loop1 inst d s p j ⦃ d' => MapInv key31 d' ∧
      sortedMap key31 bytes d' = insAll (sortedMap key31 bytes d)
        ((p.val.drop j.val).map fun x =>
          (JAM.Trie.keyOfServiceData s.val (JAM.Codec.fixed 4 (2 ^ 32 - 2) ++ octets32 x.key), bytes x.value)) ∧
      d'.val.length ≤ d.val.length + (p.val.length - j.val) ⦄ := by
  unfold put_account_loop1
  dsimp only
  split
  · have hj : j.val < p.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step with key_of_preimage_spec inst hH s x.key as ⟨k, hk⟩
    step with vec_u8_clone_spec x.value as ⟨v, hv⟩
    step with dict_insert_spec d k v hd (by omega) as ⟨d1, h1, h1i, h1l⟩
    step as ⟨j2, hj2⟩
    have h2 := put_account_loop1_spec inst hH d1 s p j2 h1i (by rw [hj2]; omega)
    step with h2 as ⟨d2, h2i, h2e, h2l⟩
    refine ⟨h2i, ?_, by rw [hj2] at h2l; omega⟩
    rw [h2e, h1, hj2, List.drop_eq_getElem_cons hj, List.map_cons, insAll_cons, hk, hv, ← hx]
  · have : p.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, insAll_nil, hd]
termination_by p.val.length - j.val
decreasing_by scalar_decr_tac

/-- One account's pairs, inserted into a state dictionary: jam-lean's `Serialize.account`, in order. -/
theorem put_account_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8)) (s : U32) (a : jam_account.ServiceAccount)
    (hd : MapInv key31 d) (ha : AcctInv a)
    (hcap : d.val.length + 1 + a.entries.val.length + a.preimages.val.length ≤ Usize.max) :
    put_account inst d s a ⦃ d' => MapInv key31 d' ∧
      sortedMap key31 bytes d' = insAll (sortedMap key31 bytes d) (JAM.Serialize.account s.val (accountOf a)) ∧
      d'.val.length ≤ d.val.length + 1 + a.entries.val.length + a.preimages.val.length ⦄ := by
  unfold put_account
  step with key_of_service_spec 255#u8 s as ⟨k, hk⟩
  step with account_info_spec a as ⟨v, hv⟩
  step with dict_insert_spec d k v hd (by omega) as ⟨d1, h1, h1i, h1l⟩
  have hase : jam_collections.SortedMap.as_slice jam_account.Key27.Insts.Jam_collectionsKey a.entries =
      ok (alloc.vec.Vec.deref a.entries) := rfl
  have hasp : jam_collections.SortedMap.as_slice jam_collections.ArrayU832.Insts.Jam_collectionsKey a.preimages =
      ok (alloc.vec.Vec.deref a.preimages) := rfl
  have hde : (alloc.vec.Vec.deref a.entries).val = a.entries.val := by simp [alloc.vec.Vec.deref]
  have hdp : (alloc.vec.Vec.deref a.preimages).val = a.preimages.val := by simp [alloc.vec.Vec.deref]
  simp only [hase, hasp, bind_ok]
  have h2 := put_account_loop0_spec d1 s (alloc.vec.Vec.deref a.entries) 0#usize h1i
    (by simp only [hde]; simp; omega)
  step with h2 as ⟨d2, h2i, h2e, h2l⟩
  have h3 := put_account_loop1_spec inst hH d2 s (alloc.vec.Vec.deref a.preimages) 0#usize h2i
    (by simp only [hde, hdp] at h2l ⊢; simp at h2l ⊢; omega)
  step with h3 as ⟨d3, h3i, h3e, h3l⟩
  refine ⟨h3i, ?_, by simp only [hde, hdp] at h2l h3l; simp at h2l h3l; omega⟩
  rw [h3e, h2e, h1, account_eq, insAll_cons, insAll_append, hk, hv]
  have h0 : (0#usize).val = 0 := rfl
  simp only [hde, hdp, h0, List.drop_zero]
  have he : (accountOf a).entries.toList = a.entries.val.map (entry key27 bytes) :=
    sortedMap_toList _ _ _ ha.1
  have hp : (accountOf a).preimages.toList = a.preimages.val.map (entry octets32 bytes) :=
    sortedMap_toList _ _ _ ha.2
  rw [he, hp]
  simp [List.map_map, Function.comp_def, entry]

/-- The number of pairs one account contributes to $T(\sigma)$ (at most). -/
def acctLoad (a : jam_account.ServiceAccount) : Nat := 1 + a.entries.val.length + a.preimages.val.length

/-- The pairs the accounts contribute, in order. -/
def acctsPairs (l : List (jam_collections.Entry Std.U32 jam_account.ServiceAccount)) :
    List (List UInt8 × List UInt8) :=
  l.flatMap fun e => JAM.Serialize.account e.key.val (accountOf e.value)

theorem put_accounts_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8))
    (s : Slice (jam_collections.Entry Std.U32 jam_account.ServiceAccount)) (i : Usize)
    (hd : MapInv key31 d) (hs : ∀ e ∈ s.val, AcctInv e.value)
    (hcap : d.val.length + ((s.val.drop i.val).map fun e => acctLoad e.value).sum ≤ Usize.max) :
    put_accounts_loop inst d s i ⦃ d' => MapInv key31 d' ∧
      sortedMap key31 bytes d' = insAll (sortedMap key31 bytes d) (acctsPairs (s.val.drop i.val)) ∧
      d'.val.length ≤ d.val.length + ((s.val.drop i.val).map fun e => acctLoad e.value).sum ⦄ := by
  unfold put_accounts_loop
  dsimp only
  split
  · have hi : i.val < s.val.length := by scalar_tac
    have hd' := List.drop_eq_getElem_cons hi
    rw [hd'] at hcap ⊢
    simp only [List.map_cons, List.sum_cons, acctLoad] at hcap
    step as ⟨e, he⟩
    simp only [← he] at hcap ⊢
    have hae : AcctInv e.value := by rw [he]; exact hs _ (List.getElem_mem _)
    step with put_account_spec inst hH d e.key e.value hd hae (by omega) as ⟨d1, h1i, h1e, h1l⟩
    step as ⟨i2, hi2⟩
    have h2 := put_accounts_loop_spec inst hH d1 s i2 h1i hs (by rw [hi2]; simp only [acctLoad]; omega)
    step with h2 as ⟨d2, h2i, h2e, h2l⟩
    refine ⟨h2i, ?_, ?_⟩
    · rw [h2e, h1e, hi2, acctsPairs, acctsPairs, List.flatMap_cons, insAll_append]
    · rw [hi2] at h2l
      simp only [List.map_cons, List.sum_cons, acctLoad] at h2l ⊢
      omega
  · have : s.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, insAll_nil, hd, acctsPairs]
termination_by s.val.length - i.val
decreasing_by scalar_decr_tac

/-- All accounts' pairs, inserted in ascending service order: jam-lean's
    `s.accounts.toList.flatMap fun (i, a) => Serialize.account i a`, for an accounts dictionary
    satisfying `AccountsInv`. -/
theorem put_accounts_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap Key31 (alloc.vec.Vec U8))
    (accts : jam_collections.SortedMap Std.U32 jam_account.ServiceAccount)
    (hd : MapInv key31 d) (ha : AccountsInv accts)
    (hcap : d.val.length + (accts.val.map fun e => acctLoad e.value).sum ≤ Usize.max) :
    put_accounts inst d accts ⦃ d' => MapInv key31 d' ∧
      sortedMap key31 bytes d' = insAll (sortedMap key31 bytes d)
        ((accountsOf accts).toList.flatMap fun (i, a) => JAM.Serialize.account i a) ∧
      d'.val.length ≤ d.val.length + (accts.val.map fun e => acctLoad e.value).sum ⦄ := by
  unfold put_accounts
  have has : jam_collections.SortedMap.as_slice jam_collections.U32.Insts.Jam_collectionsKey accts =
      ok (alloc.vec.Vec.deref accts) := rfl
  have hdz : (alloc.vec.Vec.deref accts).val = accts.val := by simp [alloc.vec.Vec.deref]
  simp only [has, bind_ok]
  have h0 : (0#usize).val = 0 := rfl
  have h := put_accounts_loop_spec inst hH d (alloc.vec.Vec.deref accts) 0#usize hd
    (by rw [hdz]; exact ha.2) (by rw [h0, List.drop_zero, hdz]; exact hcap)
  rw [h0, List.drop_zero, hdz] at h
  apply WP.spec_mono h
  rintro d' ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, h3⟩
  rw [h2]
  congr 1
  rw [accountsOf, sortedMap_toList _ _ _ ha.1, acctsPairs, List.flatMap_map]
  rfl

/-! ## $C(14)$: the ready queue $\omega$ -/

/-- One ready entry's encoding. -/
def readyEnc (e : JAM.ReadyEntry) : List UInt8 := e.1.encode ++ JAM.Serialize.hashSet e.2

@[step] theorem encode_ready_entry_spec (e : jam_accumulate.accumulation.ReadyEntry)
    (he : Bridge.Acc.ReadyInv e) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (readyEnc (Bridge.Acc.readyEntryOf e)).length ≤ Usize.max) :
    encode_ready_entry e out ⦃ out' => bytes out' = bytes out ++ readyEnc (Bridge.Acc.readyEntryOf e) ⦄ := by
  unfold encode_ready_entry
  simp only [readyEnc, Bridge.Acc.readyEntryOf, List.length_append] at hlen ⊢
  have h1 := Refines.JamCodec.workReport_encode_refines e.report he.1.1 he.1.2 out (by omega)
  step with h1 as ⟨o1, p1⟩
  have l1 := Refines.JamCodec.bytes_length_of p1
  step with encode_hash_set_spec e.deps he.2 o1 (by omega) as ⟨o2, p2⟩
  rw [p2, p1, List.append_assoc]

theorem ready_queue_loop_spec (q : Slice jam_accumulate.accumulation.ReadyEntry)
    (hq : ∀ e ∈ q.val, Bridge.Acc.ReadyInv e) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun e => readyEnc (Bridge.Acc.readyEntryOf e)) (q.val.drop i.val)).length ≤
      Usize.max) :
    encode_ready_queue_loop q out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq (fun e => readyEnc (Bridge.Acc.readyEntryOf e)) (q.val.drop i.val) ⦄ := by
  unfold encode_ready_queue_loop
  dsimp only
  split
  · have hi : i.val < q.val.length := by scalar_tac
    have hd : q.val.drop i.val = q.val[i.val] :: q.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    have hpx : Bridge.Acc.ReadyInv v := by rw [hv]; exact hq _ (List.getElem_mem _)
    step with encode_ready_entry_spec v hpx out (by omega) as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := ready_queue_loop_spec q hq out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : q.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by q.val.length - i.val
decreasing_by scalar_decr_tac

/-- One slot of $\omega$, with its count. -/
@[step] theorem encode_ready_queue_spec (q : Slice jam_accumulate.accumulation.ReadyEntry)
    (hq : ∀ e ∈ q.val, Bridge.Acc.ReadyInv e) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq readyEnc (q.val.map Bridge.Acc.readyEntryOf)).length ≤ Usize.max) :
    encode_ready_queue q out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.varSeq readyEnc (q.val.map Bridge.Acc.readyEntryOf) ⦄ := by
  unfold encode_ready_queue
  rw [Spec.Codec.varSeq_map_comp, Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = q.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Refines.JamCodec.slice_len_lt q)
  have h1 := Refines.JamCodec.encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  rw [hi1] at h1post
  have hl1 := Refines.JamCodec.bytes_length_of h1post
  have h2 := ready_queue_loop_spec q hq out1 0#usize (by simpa using (show _ ≤ _ by omega))
  step with h2 as ⟨out2, h2post⟩
  rw [h2post, h1post, List.append_assoc]
  simp

theorem ready_loop_spec (w : Slice (alloc.vec.Vec jam_accumulate.accumulation.ReadyEntry))
    (hw : ∀ q ∈ w.val, ∀ e ∈ q.val, Bridge.Acc.ReadyInv e) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq (fun q => JAM.Codec.varSeq readyEnc (q.val.map Bridge.Acc.readyEntryOf))
      (w.val.drop i.val)).length ≤ Usize.max) :
    encode_ready_loop w out i ⦃ out' => bytes out' = bytes out ++
      JAM.Codec.seq (fun q => JAM.Codec.varSeq readyEnc (q.val.map Bridge.Acc.readyEntryOf)) (w.val.drop i.val) ⦄ := by
  unfold encode_ready_loop
  dsimp only
  split
  · have hi : i.val < w.val.length := by scalar_tac
    have hd : w.val.drop i.val = w.val[i.val] :: w.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    have hpx : ∀ e ∈ (alloc.vec.Vec.deref v).val, Bridge.Acc.ReadyInv e := by
      rw [hdv, hv]; exact hw _ (List.getElem_mem _)
    have h1 := encode_ready_queue_spec (alloc.vec.Vec.deref v) hpx out (by rw [hdv]; omega)
    rw [hdv] at h1
    step with h1 as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := ready_loop_spec w hw out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : w.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by w.val.length - i.val
decreasing_by scalar_decr_tac

/-- $C(14)$: $\omega$ as jam-lean's `Serialize.ready` of the bridged queue, for entries satisfying
    `ReadyInv` (the accumulation child's invariant: sorted report sets and dependencies). -/
theorem encode_ready_spec (w : Slice (alloc.vec.Vec jam_accumulate.accumulation.ReadyEntry))
    (hw : ∀ q ∈ w.val, ∀ e ∈ q.val, Bridge.Acc.ReadyInv e) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.ready (w.val.map fun q => q.val.map Bridge.Acc.readyEntryOf)).length ≤
      Usize.max) :
    encode_ready w out ⦃ out' => bytes out' = bytes out ++
      JAM.Serialize.ready (w.val.map fun q => q.val.map Bridge.Acc.readyEntryOf) ⦄ := by
  have he : JAM.Serialize.ready (w.val.map fun q => q.val.map Bridge.Acc.readyEntryOf) =
      JAM.Codec.seq (fun q => JAM.Codec.varSeq readyEnc (q.val.map Bridge.Acc.readyEntryOf)) w.val := by
    rw [ready_eq, seq_map_comp]; rfl
  rw [he] at hlen ⊢
  have := ready_loop_spec w hw out 0#usize (by simpa using hlen)
  simpa [encode_ready] using this

end Refines.JamBlock.Serialize
