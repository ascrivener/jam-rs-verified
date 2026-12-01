import Refines.JamCodec
import Spec.Decode
import Spec.ByteArray
import Spec.JamPvm.Blob

/-! # The Rust decoders refine jam-lean's (GP v0.8.1 Appendix C, $\mathcal{E}^{-1}$)

Each `*_at bs pos` of `crates/jam-codec` reads one term at offset `pos`. Its theorem says it terminates
without panicking and returns, through the bridge, exactly what jam-lean's decoder returns at that offset
(`Spec.Decode.at?`): the same term and offset after it, or `none` exactly when jam-lean's decoder fails.
The error message is not compared. jam-lean's decoders are used only through `Spec/Decode.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCodec

open jam_codec Bridge Spec.Decode

/-! ## Octet strings -/

/-- Two `ByteArray`s with the same octets are equal. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [Spec.toList_eq_data, Spec.toList_eq_data] at h
  cases a; cases b
  simp only [ByteArray.mk.injEq]
  exact Array.toList_inj.mp h

/-- The octets `bs[pos .. pos + n)`, as jam-lean's `extract` of the slice's `ByteArray`. -/
theorem blob_extract (bs : Slice U8) (pos n : Nat) :
    (blob bs).extract pos (pos + n) = ⟨(((sbytes bs).drop pos).take n).toArray⟩ := by
  apply byteArray_eq_of_toList
  rw [blob, Spec.extract_toList_ofList, Spec.toList_ofList, Nat.add_sub_cancel_left]

@[simp] theorem blob_size (bs : Slice U8) : (blob bs).size = bs.val.length := by
  simp [blob]

/-- Loop of `bytes_at`: positions below `i` already hold `bs[pos ..]`. -/
theorem bytes_at_loop_spec {N : Usize} (bs : Slice U8) (pos : Usize) (a : Std.Array U8 N) (i : Usize)
    (hi : i.val ≤ N.val) (hb : pos.val + N.val ≤ bs.val.length)
    (ha : a.val.take i.val = (bs.val.drop pos.val).take i.val) :
    bytes_at_loop bs pos a i ⦃ a' => a'.val = (bs.val.drop pos.val).take N.val ⦄ := by
  unfold bytes_at_loop
  split
  · step*
    rw [a1_post, Std.Array.set_val_eq]
    apply List.ext_getElem?
    intro j
    have hlen : a.val.length = N.val := a.property
    rw [List.getElem?_take, List.getElem?_take, i3_post]
    by_cases hj : j < i.val
    · have := congrArg (·[j]?) ha
      simp only [List.getElem?_take, if_pos hj] at this
      rw [if_pos (by omega), if_pos (by omega), List.getElem?_set_ne (by omega), this]
    · by_cases hji : j = i.val
      · subst hji
        rw [if_pos (by omega), if_pos (by omega), List.getElem?_set_self (by scalar_tac),
          List.getElem?_drop, i2_post, ← i1_post]
        exact (List.getElem?_eq_getElem _).symm
      · rw [if_neg (by omega), if_neg (by omega)]
  · have heq : i.val = N.val := by scalar_tac
    have hlen : a.val.length = N.val := a.property
    simp only [WP.spec_ok]
    rw [← heq, ← ha, List.take_of_length_le (by omega)]
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- `bytes_at::<N>` refines `JAM.Decoder.bytes N`. -/
@[step]
theorem bytes_at_spec (N : Usize) (bs : Slice U8) (pos : Usize) :
    bytes_at N bs pos ⦃ r =>
      r.map (fun q => (ablob q.1, q.2.val)) = at? (JAM.Decoder.bytes N.val) (blob bs) pos.val ⦄ := by
  unfold bytes_at
  dsimp only
  split
  · simp only [WP.spec_ok, Option.map_none]
    rw [at?_bytes, blob_size, if_neg (by scalar_tac)]
  · step*
    · simp only [Option.map_none]; rw [at?_bytes, blob_size, if_neg (by scalar_tac)]
    · step with bytes_at_loop_spec bs pos (Array.repeat N 0#u8) 0#usize (by simp) (by scalar_tac)
        (by simp) as ⟨a1, ha1⟩
      step*
      rw [at?_bytes, blob_size, if_pos (by scalar_tac)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, by scalar_tac⟩
      rw [blob_extract]
      simp only [ablob, ha1, sbytes_def, List.map_take, List.map_drop]

/-- `byte_at` refines `JAM.Decoder.byte`. -/
@[step]
theorem byte_at_spec (bs : Slice U8) (pos : Usize) :
    byte_at bs pos ⦃ r =>
      r.map (fun q => (UInt8.ofNat q.1.val, q.2.val)) = at? JAM.Decoder.byte (blob bs) pos.val ⦄ := by
  unfold byte_at
  dsimp only
  split
  · simp only [WP.spec_ok, Option.map_none]
    rw [at?_byte, dif_neg (by simp; scalar_tac)]
  · step*
    rw [at?_byte, dif_pos (by simp; scalar_tac)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by scalar_tac⟩
    have : (blob bs)[pos.val]? = some (UInt8.ofNat i1.val) := by
      simp only [blob, Spec.getElem?_ofList, sbytes_def, List.getElem?_map, i1_post]
      rw [List.getElem?_eq_getElem (by scalar_tac)]; rfl
    rw [getElem?_pos (blob bs) pos.val (by simp; scalar_tac)] at this
    exact (Option.some.inj this).symm

/-- `fixed_at bs pos n` refines `JAM.Decoder.fixed n`, for `n ≤ 8`. -/
@[step]
theorem fixed_at_spec (bs : Slice U8) (pos n : Usize) (hn : n.val ≤ 8) :
    fixed_at bs pos n ⦃ r =>
      r.map (fun q => (q.1.val, q.2.val)) = at? (JAM.Decoder.fixed n.val) (blob bs) pos.val ⦄ := by
  unfold fixed_at
  dsimp only
  split
  · simp only [WP.spec_ok, Option.map_none]
    rw [at?_fixed, blob_size, if_neg (by scalar_tac)]
  · step*
    · simp only [Option.map_none]; rw [at?_fixed, blob_size, if_neg (by scalar_tac)]
    · rw [at?_fixed, blob_size, if_pos (by scalar_tac)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, by scalar_tac⟩
      rw [i3_post, blob_extract, Spec.toList_ofList]

theorem usize_max_le_u64 : Usize.max ≤ 2 ^ 64 - 1 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- The value of `JAM.Decoder.fixed n` is below $2^{8n}$. -/
theorem at?_fixed_lt {b : ByteArray} {pos n x p : Nat} (h : at? (JAM.Decoder.fixed n) b pos = some (x, p)) :
    x < 256 ^ n := by
  rw [at?_fixed] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have := Spec.Codec.decodeLE_lt (b.extract pos (pos + n)).toList
    have hl : (b.extract pos (pos + n)).toList.length = n := by
      rw [Spec.toList_eq_data, ByteArray.data_extract]; simp; omega
    rwa [hl] at this
  · exact absurd h (by simp)

/-- `seq_len_at` refines the length prefix of `JAM.Decoder.varSeq`: $\mathcal{E}^{-1}$ of the length,
    rejected if it exceeds the octets left. -/
@[step]
theorem seq_len_at_spec (bs : Slice U8) (pos : Usize) :
    seq_len_at bs pos ⦃ r =>
      r.map (fun q => (q.1.val, q.2.val)) =
        (PVM.Blob.decodeNat? (blob bs) pos.val).bind (fun q =>
          if q.1 > (blob bs).size - q.2 then none else some q) ⦄ := by
  unfold seq_len_at
  have hd := decode_nat_spec bs pos
  step with hd as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨⟨n, p⟩⟩
  · simp
  · simp only [Option.map_some, Option.bind_some, blob_size]
    have hp : p.val ≤ bs.val.length := by
      have := Spec.Pvm.decodeNat?_le ho.symm; simpa [blob] using this
    step*
    · rw [if_pos (by
        have : i2.val = bs.val.length - p.val := by
          have := usize_max_le_u64
          rw [i2_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)]
          scalar_tac
        scalar_tac)]
      rfl
    · have hi2 : i2.val = bs.val.length - p.val := by
        have := usize_max_le_u64
        rw [i2_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)]
        scalar_tac
      rw [if_neg (by scalar_tac)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [i3_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]

/-! ## Header terms -/

/-- `ticket_at` refines `JAM.Ticket.decode`. -/
@[step]
theorem ticket_at_spec (bs : Slice U8) (pos : Usize) :
    ticket_at bs pos ⦃ r =>
      r.map (fun q => (ticket q.1, q.2.val)) = at? JAM.Ticket.decode (blob bs) pos.val ⦄ := by
  unfold ticket_at
  rw [at?_ticket]
  step with bytes_at_spec 32#usize bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨id, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    step with fixed_at_spec bs p 1#usize (by simp) as ⟨o1, ho1⟩
    have ho1 : _ = at? (JAM.Decoder.fixed 1) (blob bs) p.val := ho1
    rw [← ho1]
    rcases o1 with _ | ⟨e, q⟩
    · simp
    · have he : e.val < 256 := by
        have := at?_fixed_lt ho1.symm; simpa using this
      step*
      simp only [Option.map_some, ticket, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [i_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]

/-- Loop of `tickets_at`: `n - i` more tickets from offset `p`, appended to `acc`. -/
theorem tickets_at_loop_spec (bs : Slice U8) (n : Usize) (acc : alloc.vec.Vec Ticket) (p i : Usize)
    (hi : i.val ≤ n.val) (hacc : acc.val.length + (n.val - i.val) ≤ Usize.max) :
    tickets_at_loop bs n acc p i ⦃ r =>
      r.map (fun q => (q.1.val.map ticket, q.2.val)) =
        (at? (JAM.Decoder.seqN (n.val - i.val) JAM.Ticket.decode) (blob bs) p.val).map
          (fun s => (acc.val.map ticket ++ s.1, s.2)) ⦄ := by
  unfold tickets_at_loop
  split
  · have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    rw [hk, at?_seqN_succ]
    step with ticket_at_spec bs p as ⟨o, ho⟩
    rw [← ho]
    rcases o with _ | ⟨t, q⟩
    · simp
    · simp only [Option.map_some, Option.bind_some]
      step*
      · simp only [acc1_post, List.length_append, List.length_singleton]; scalar_tac
      · rw [r_post, i1_post, acc1_post, Option.map_map]
        congr 1; funext s
        simp
  · have : n.val - i.val = 0 := by scalar_tac
    rw [this, at?_seqN_zero]; simp
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `validator_keys_at` refines a key pair of the epoch marker. -/
@[step]
theorem validator_keys_at_spec (bs : Slice U8) (pos : Usize) :
    validator_keys_at bs pos ⦃ r =>
      r.map (fun q => (validatorKeys q.1, q.2.val)) = at? Spec.Decode.keyPair (blob bs) pos.val ⦄ := by
  unfold validator_keys_at
  rw [at?_keyPair]
  step with bytes_at_spec 32#usize bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨k1, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    step with bytes_at_spec 32#usize bs p as ⟨o1, ho1⟩
    rw [← ho1]
    rcases o1 with _ | ⟨k2, q⟩
    · simp
    · simp [validatorKeys]

/-- Loop of `validators_at`: `n - i` more key pairs from offset `p`, appended to `acc`. -/
theorem validators_at_loop_spec (bs : Slice U8) (n : Usize) (acc : alloc.vec.Vec ValidatorKeys) (p i : Usize)
    (hi : i.val ≤ n.val) (hacc : acc.val.length + (n.val - i.val) ≤ Usize.max) :
    validators_at_loop bs n acc p i ⦃ r =>
      r.map (fun q => (q.1.val.map validatorKeys, q.2.val)) =
        (at? (JAM.Decoder.seqN (n.val - i.val) Spec.Decode.keyPair) (blob bs) p.val).map
          (fun s => (acc.val.map validatorKeys ++ s.1, s.2)) ⦄ := by
  unfold validators_at_loop
  split
  · have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    rw [hk, at?_seqN_succ]
    step with validator_keys_at_spec bs p as ⟨o, ho⟩
    rw [← ho]
    rcases o with _ | ⟨t, q⟩
    · simp
    · simp only [Option.map_some, Option.bind_some]
      step*
      · simp only [acc1_post, List.length_append, List.length_singleton]; scalar_tac
      · rw [r_post, i1_post, acc1_post, Option.map_map]
        congr 1; funext s
        simp
  · have : n.val - i.val = 0 := by scalar_tac
    rw [this, at?_seqN_zero]; simp
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- Loop of `hashes_at`: `n - i` more 32-octet keys from offset `p`, appended to `acc`. -/
theorem hashes_at_loop_spec (bs : Slice U8) (n : Usize) (acc : alloc.vec.Vec (Std.Array U8 32#usize)) (p i : Usize)
    (hi : i.val ≤ n.val) (hacc : acc.val.length + (n.val - i.val) ≤ Usize.max) :
    hashes_at_loop bs n acc p i ⦃ r =>
      r.map (fun q => (q.1.val.map ablob, q.2.val)) =
        (at? (JAM.Decoder.seqN (n.val - i.val) (JAM.Decoder.bytes 32)) (blob bs) p.val).map
          (fun s => (acc.val.map ablob ++ s.1, s.2)) ⦄ := by
  unfold hashes_at_loop
  split
  · have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    rw [hk, at?_seqN_succ]
    step with bytes_at_spec 32#usize bs p as ⟨o, ho⟩
    rw [← ho]
    rcases o with _ | ⟨t, q⟩
    · simp
    · simp only [Option.map_some, Option.bind_some]
      step*
      · simp only [acc1_post, List.length_append, List.length_singleton]; scalar_tac
      · rw [r_post, i1_post, acc1_post, Option.map_map]
        congr 1; funext s
        simp
  · have : n.val - i.val = 0 := by scalar_tac
    rw [this, at?_seqN_zero]; simp
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- jam-lean's $\updownarrow$ prefix, split as the Rust splits it: the checked length (`seq_len_at`), then the
    terms. -/
theorem at?_varSeq_split {α : Type} (d : JAM.Decoder α) (b : ByteArray) (pos : Nat) :
    at? (JAM.Decoder.varSeq d) b pos =
      ((PVM.Blob.decodeNat? b pos).bind (fun q => if q.1 > b.size - q.2 then none else some q)).bind
        (fun r => at? (JAM.Decoder.seqN r.1 d) b r.2) := by
  rw [at?_varSeq]
  rcases PVM.Blob.decodeNat? b pos with _ | ⟨n, p⟩
  · rfl
  · simp only [Option.bind_some]
    split <;> rfl

/-- `var_hashes_at` refines `JAM.Decoder.varSeq (JAM.Decoder.bytes 32)`. -/
@[step]
theorem var_hashes_at_spec (bs : Slice U8) (pos : Usize) :
    var_hashes_at bs pos ⦃ r =>
      r.map (fun q => (q.1.val.map ablob, q.2.val)) =
        at? (JAM.Decoder.varSeq (JAM.Decoder.bytes 32)) (blob bs) pos.val ⦄ := by
  unfold var_hashes_at
  rw [at?_varSeq_split]
  step with seq_len_at_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨n, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    step with hashes_at_loop_spec bs n (alloc.vec.Vec.new _) p 0#usize (by simp) (by simp; scalar_tac)
      as ⟨r, hr⟩
    rw [hr]
    simp

private theorem vec_new_val (α : Type) : (alloc.vec.Vec.new α).val = [] := rfl

/-- `epoch_mark_at` refines `JAM.decodeEpochMark` ($\mathcal{E}_E^{-1}$). -/
@[step]
theorem epoch_mark_at_spec (bs : Slice U8) (pos : Usize) :
    epoch_mark_at bs pos ⦃ r =>
      r.map (fun q => (q.1.map epochMark, q.2.val)) = at? JAM.decodeEpochMark (blob bs) pos.val ⦄ := by
  unfold epoch_mark_at
  rw [at?_epochMark]
  step with decode_nat_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨d, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    by_cases h0 : d = 0#u64
    · subst h0; simp
    have h0' : d.val ≠ 0 := fun h => h0 (by scalar_tac)
    by_cases h1 : d = 1#u64
    · have hv : d.val = 1 := by scalar_tac
      show (if d = 0#u64 then _ else _) ⦃ _ ⦄
      rw [if_neg h0, if_pos h1]
      simp only [hv, Nat.one_ne_zero, ↓reduceIte]
      step with bytes_at_spec 32#usize bs p as ⟨o1, ho1⟩
      rw [← ho1]
      rcases o1 with _ | ⟨e, p1⟩; · simp
      simp only [Option.map_some, Option.bind_some]
      step with bytes_at_spec 32#usize bs p1 as ⟨o2, ho2⟩
      rw [← ho2]
      rcases o2 with _ | ⟨t, p2⟩; · simp
      simp only [Option.map_some, Option.bind_some]
      rw [at?_varSeq_split]
      step with seq_len_at_spec bs p2 as ⟨o3, ho3⟩
      rw [← ho3]
      rcases o3 with _ | ⟨n, p3⟩; · simp
      simp only [Option.map_some, Option.bind_some]
      step with validators_at_loop_spec bs n (alloc.vec.Vec.new _) p3 0#usize (by simp) (by simp; scalar_tac)
        as ⟨o4, ho4⟩
      simp only [Nat.sub_zero, vec_new_val, List.map_nil, List.nil_append] at ho4
      rcases o4 with _ | ⟨v, p4⟩
      · simp only [Option.map_none] at ho4
        rw [Option.map_eq_none_iff.mp ho4.symm]; simp
      · simp only [Option.map_some] at ho4
        obtain ⟨⟨v', p4'⟩, hv, hv'⟩ := Option.map_eq_some_iff.mp ho4.symm
        rw [hv]
        simp only [Prod.mk.injEq] at hv'
        simp [epochMark, hv'.1, hv'.2]
    · have h1' : d.val ≠ 1 := fun h => h1 (by scalar_tac)
      simp [h0, h1, h0', h1']

/-- A Rust `u8` is 0 (or 1) exactly when its octet is. -/
theorem u8_ofNat_eq_iff (d : U8) (k : Nat) (hk : k < 256) :
    UInt8.ofNat d.val = UInt8.ofNat k ↔ d.val = k := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    simp at this
    have hd : d.val < 256 := by scalar_tac
    omega
  · intro h; rw [h]

/-- `winners_mark_at bs pos e` refines `JAM.Decoder.opt (JAM.Decoder.seqN e JAM.Ticket.decode)`. -/
@[step]
theorem winners_mark_at_spec (bs : Slice U8) (pos e : Usize) :
    winners_mark_at bs pos e ⦃ r =>
      r.map (fun q => (q.1.map (fun ts => ts.val.map ticket), q.2.val)) =
        at? (JAM.Decoder.opt (JAM.Decoder.seqN e.val JAM.Ticket.decode)) (blob bs) pos.val ⦄ := by
  unfold winners_mark_at
  rw [at?_opt]
  step with byte_at_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨d, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    by_cases h0 : d = 0#u8
    · have : d.val = 0 := by scalar_tac
      simp [h0]
    have h0' : ¬ UInt8.ofNat d.val = 0 := fun h => h0 (by
      have := (u8_ofNat_eq_iff d 0 (by decide)).mp (by simpa using h); scalar_tac)
    by_cases h1 : d = 1#u8
    · have h1' : UInt8.ofNat d.val = 1 := by
        have : d.val = 1 := by scalar_tac
        rw [this]; rfl
      rw [if_neg h0', if_pos h1']
      show (if d = 0#u8 then _ else _) ⦃ _ ⦄
      rw [if_neg h0, if_pos h1]
      step with tickets_at_loop_spec bs e (alloc.vec.Vec.new _) p 0#usize (by simp) (by simp; scalar_tac)
        as ⟨o1, ho1⟩
      simp only [Nat.sub_zero, vec_new_val, List.map_nil, List.nil_append] at ho1
      rcases o1 with _ | ⟨ts, q⟩
      · simp only [Option.map_none] at ho1
        rw [Option.map_eq_none_iff.mp ho1.symm]; simp
      · simp only [Option.map_some] at ho1
        obtain ⟨⟨ts', q'⟩, hv, hv'⟩ := Option.map_eq_some_iff.mp ho1.symm
        rw [hv]
        simp only [Prod.mk.injEq] at hv'
        simp [hv'.1, hv'.2]
    · have h1' : ¬ UInt8.ofNat d.val = 1 := fun h => h1 (by
        have := (u8_ofNat_eq_iff d 1 (by decide)).mp (by simpa using h); scalar_tac)
      simp [h0, h1, h0', h1']

/-- `header_at` refines `JAM.Header.decode p` ($\mathcal{E}^{-1}$ for $\mathbf{H}$) at any offset,
for `p.epochLen = epoch_len`. -/
@[step]
theorem header_at_spec (p : JAM.Params) (bs : Slice U8) (pos e : Usize) (hp : p.epochLen = e.val) :
    header_at bs pos e ⦃ r =>
      r.map (fun q => (header q.1, q.2.val)) = at? (JAM.Header.decode p) (blob bs) pos.val ⦄ := by
  unfold header_at
  rw [at?_header, hp]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p3 4#usize (by simp) as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  have h4 : x4.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho4]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with epoch_mark_at_spec bs p4 as ⟨o5, ho5⟩
  rw [← ho5]; rcases o5 with _ | ⟨x5, p5⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with winners_mark_at_spec bs p5 e as ⟨o6, ho6⟩
  rw [← ho6]; rcases o6 with _ | ⟨x6, p6⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p6 2#usize (by simp) as ⟨o7, ho7⟩
  rw [← ho7]; rcases o7 with _ | ⟨x7, p7⟩; · simp
  have h7 : x7.val < 256 ^ 2 := at?_fixed_lt (by rw [← ho7]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 96#usize bs p7 as ⟨o8, ho8⟩
  rw [← ho8]; rcases o8 with _ | ⟨x8, p8⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_hashes_at_spec bs p8 as ⟨o9, ho9⟩
  rw [← ho9]; rcases o9 with _ | ⟨x9, p9⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 96#usize bs p9 as ⟨o10, ho10⟩
  rw [← ho10]; rcases o10 with _ | ⟨x10, p10⟩; · simp
  simp only [Option.map_some]
  step with UScalar.cast_inBounds_spec .U32 x4 (by simp at h4 ⊢; scalar_tac) as ⟨i, hi⟩
  step with UScalar.cast_inBounds_spec .U16 x7 (by simp at h7 ⊢; scalar_tac) as ⟨i1, hi1⟩
  simp [header, hi, hi1]

/-- **T1.** `decode_header` refines jam-lean's header decoder $\mathcal{E}^{-1}$ for $\mathbf{H}$:
it accepts exactly the blobs `JAM.Decoder.run (JAM.Header.decode p)` accepts (a whole header, with
no octet left over), with the same header, for `p.epochLen = epoch_len`. -/
@[step]
theorem decode_header_spec (p : JAM.Params) (bs : Slice U8) (e : Usize) (hp : p.epochLen = e.val) :
    decode_header bs e ⦃ r =>
      r.map header = (JAM.Decoder.run (JAM.Header.decode p) (blob bs)).toOption ⦄ := by
  unfold decode_header
  rw [run_toOption]
  step with header_at_spec p bs 0#usize e hp as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨h, q⟩
  · simp
  · simp only [Option.map_some]
    by_cases hq : q = Slice.len bs
    · simp [hq]
    · have hq' : q.val ≠ bs.val.length := fun h' => hq (by scalar_tac)
      simp [hq, hq']

/-- `decode_header_spec`'s parameter hypothesis is satisfiable: at `JAM.Params.tiny` (E = 12). -/
theorem decode_header_tiny (bs : Slice U8) :
    decode_header bs 12#usize ⦃ r =>
      r.map header = (JAM.Decoder.run (JAM.Header.decode JAM.Params.tiny) (blob bs)).toOption ⦄ :=
  decode_header_spec JAM.Params.tiny bs 12#usize rfl

/-- A header the Rust decoder accepts encodes (jam-lean's $\mathcal{E}(\mathbf{H})$ of its bridge) to
exactly as many octets as the input: the decoders are canonical, so re-encoding loses nothing
(`Spec.Decode.encLen_header`). -/
theorem decode_header_encode_length (p : JAM.Params) (bs : Slice U8) (e : Usize)
    (hp : p.epochLen = e.val) (h : Header) (hd : decode_header bs e = ok (some h)) :
    (header h).encode.length = bs.val.length := by
  have hs := decode_header_spec p bs e hp
  rw [hd, WP.spec_ok, run_toOption] at hs
  split at hs
  · rename_i x q hat
    split at hs
    · rename_i hq
      simp only [Option.map_some, Option.some.injEq] at hs
      have := encLen_header p (blob bs) 0 x q hat
      rw [hs]; rw [hq, blob_size] at this; omega
    · simp at hs
  · simp at hs

/-- **Header `hfit` from decoding.** A header the Rust decoder accepts satisfies `hfit`
(`(header h).encode.length ≤ usize::MAX`), the hypothesis of `Refines.JamBlock.header_hash_spec`:
its encoding is no longer than the input slice. -/
theorem decode_header_hfit (p : JAM.Params) (bs : Slice U8) (e : Usize)
    (hp : p.epochLen = e.val) (h : Header) (hd : decode_header bs e = ok (some h)) :
    (header h).encode.length ≤ Usize.max := by
  rw [decode_header_encode_length p bs e hp h hd]
  scalar_tac

end Refines.JamCodec
