import Generated.JamAccount.Funs
import Bridge.JamAccount
import Bridge.JamTrie
import Spec.JamAccount
import Spec.ByteArray
import Refines.JamCodec
import Refines.JamCollections
import Refines.JamHash.Blake2b

/-! # The Rust service accounts refine jam-lean's (GP v0.8.1 §9)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamAccount.lean`.

Each theorem states that a function of `crates/jam-account`, as translated by Aeneas, terminates
without panicking and returns exactly jam-lean's value, read through the bridges of
`Bridge/JamAccount.lean`, and keeps the accounts' invariant `AcctInv`.

**Hypotheses.**
* `HashRefines inst.hash256` for functions taking a `jam_hash::Blake2b256` instance: the instance computes Blake2b-256
  (shared with jam-trie; witness `Bridge.hashRefines_model`, applied in `storage_write_model`).
* Physical size bounds, as for jam-collections' `hcap`: a key or value shorter than
  `usize::MAX − 4` octets (`hk`), and a dictionary with fewer than `usize::MAX` entries (`hcap`).
  Neither can fail on a real machine; at the host-call level the key and value come from PVM
  memory, at most $2^{32}$ octets, so `h64` discharges `hk`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccount

open jam_account Bridge Bridge.Account Bridge.JamCollections Refines.JamCollections

/-! ## The `Key27` order -/

theorem key27_length (a : Std.Array Std.U8 27#usize) : (key27 a).length = 27 := by
  simp [key27]

theorem key27_drop (a : Std.Array Std.U8 27#usize) (i : Nat) (h : i < 27) :
    (key27 a).drop i = UInt8.ofNat (a.val[i]'(by simpa using h)).val :: (key27 a).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [key27_length]; exact h)]
  simp [key27]

/-- Loop of the `[u8; 27]` comparison: from index `i`, it compares the octets from `i` on. -/
theorem key27_key_cmp_loop_spec (a b : Std.Array Std.U8 27#usize) (i : Usize)
    (hi : i.val ≤ 27) :
    Key27.Insts.Jam_collectionsKey.key_cmp_loop a b i ⦃ o =>
      o = compare ((key27 a).drop i.val) ((key27 b).drop i.val) ⦄ := by
  unfold Key27.Insts.Jam_collectionsKey.key_cmp_loop
  step*
  · have h : i.val < 27 := by scalar_tac
    have hl : i1.val < i2.val := by assumption
    rw [key27_drop a _ h, key27_drop b _ h, compare_cons, u8_compare, ← i1_post, ← i2_post,
      Nat.compare_eq_lt.mpr hl]
    rfl
  · have h : i.val < 27 := by scalar_tac
    have hne : i1 ≠ i2 := by simpa using ‹(i1 != i2) = true›
    have hne' : i1.val ≠ i2.val := fun e => hne (UScalar.eq_of_val_eq e)
    have hl : ¬ i1.val < i2.val := by assumption
    rw [key27_drop a _ h, key27_drop b _ h, compare_cons, u8_compare, ← i1_post, ← i2_post,
      Nat.compare_eq_gt.mpr (by omega)]
    rfl
  · have h : i.val < 27 := by scalar_tac
    have he : i1 = i2 := UScalar.eq_of_val_eq (by simpa using ‹¬(i1 != i2) = true›)
    rw [o_post, i3_post, key27_drop a _ h, key27_drop b _ h, compare_cons, u8_compare,
      ← i1_post, ← i2_post, he]
    simp
  · have h : i.val = 27 := by scalar_tac
    rw [h]
    simp [key27]
termination_by 27 - i.val
decreasing_by scalar_decr_tac

/-- `Key27` keys: Rust's comparison is `compare` on octet sequences (lexicographic). -/
theorem key27_keyRefines : KeyRefines Key27.Insts.Jam_collectionsKey key27 := by
  intro a b
  have := key27_key_cmp_loop_spec a b 0#usize (by simp)
  simpa [Key27.Insts.Jam_collectionsKey, Key27.Insts.Jam_collectionsKey.key_cmp] using this

/-! ## State keys -/

/-- The copy loop of `state_key_hash`: octets `0..i` of `out` already equal `h`'s. -/
@[step] theorem state_key_hash_loop_spec (h : Std.Array Std.U8 32#usize) (out : Std.Array Std.U8 27#usize)
    (i : Usize) (hi : i.val ≤ 27) (hpre : ∀ j (hj : j < i.val), out.val[j]'(by scalar_tac) = h.val[j]'(by scalar_tac)) :
    state_key_hash_loop h out i ⦃ r => r.val = h.val.take 27 ⦄ := by
  unfold state_key_hash_loop
  split
  · step*
    intro j hj
    simp only [a_post, Array.set_val_eq]
    rw [List.getElem_set]
    split
    · rename_i hij; rw [i1_post]; simp [← hij]
    · exact hpre j (by scalar_tac)
  · simp only [WP.spec_ok]
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.getElem_take]
      exact hpre j (by simp at hj; scalar_tac)
termination_by 27 - i.val
decreasing_by scalar_decr_tac

/-- A `HashRefines` hash returns, as octets, jam-lean's Blake2b-256 of its input's octets. -/
theorem hash_sbytes {f : Slice U8 → Result (Std.Array U8 32#usize)} (hH : HashRefines f)
    (s : Slice U8) :
    ∃ r, f s = ok r ∧ octets r.val = (JAM.Blake2b.hash256 ⟨(sbytes s).toArray⟩).toList := by
  obtain ⟨r, hr, hro⟩ := hH s
  refine ⟨r, hr, ?_⟩
  rw [octets_eq_byteArr, hro, Spec.toList_eq_data]; rfl

/-- The first 27 octets of $\mathcal{H}(\mathbf{x})$. -/
theorem state_key_hash_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (x : Slice U8) :
    state_key_hash inst x ⦃ k => key27 k = JAM.ServiceAccount.stateKeyHash (sbytes x) ⦄ := by
  obtain ⟨d, hd, hdo⟩ := hash_sbytes hH x
  unfold state_key_hash
  simp only [hd]
  step with state_key_hash_loop_spec d (Array.repeat 27#usize 0#u8) 0#usize (by simp)
    (fun j hj => by simp at hj) as ⟨r, hr⟩
  rw [Spec.Account.stateKeyHash_eq, ← hdo, key27, hr]
  simp [octets, List.map_take]

/-- The octets of `x ++ k`, hashed: the state-key hash of a prefix and a slice. -/
theorem key_of_prefix_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (l : Usize) (x : U64) (k : Slice U8) (hl : l.val = 4) (hk : k.val.length + 4 ≤ Usize.max) :
    (do
      let v ← jam_codec.encode_fixed l x (alloc.vec.Vec.new Std.U8)
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v k
      state_key_hash inst (alloc.vec.Vec.deref v1)) ⦃ r =>
      key27 r = JAM.ServiceAccount.stateKeyHash (JAM.Codec.fixed 4 x.val ++ sbytes k) ⦄ := by
  step with Refines.JamCodec.encode_fixed_spec l x (alloc.vec.Vec.new Std.U8) (by simp; scalar_tac)
    as ⟨v, hv⟩
  have hvl : v.val.length = 4 := by
    have := congrArg List.length hv
    simpa [bytes, Spec.Codec.length_fixed, hl] using this
  step with extend_from_slice_u8_spec v k (by omega) as ⟨v1, hv1⟩
  step with state_key_hash_spec inst hH (alloc.vec.Vec.deref v1) as ⟨r, hr⟩
  rw [hr]
  congr 1
  have : sbytes (alloc.vec.Vec.deref v1) = bytes v ++ sbytes k := by
    simp [sbytes, bytes, alloc.vec.Vec.deref, hv1]
  rw [this, hv]
  simp [bytes, hl]

/-- $C(s, \mathcal{E}_4(2^{32}-1) \frown \mathbf{k})$'s hash part. -/
theorem storage_key_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (k : Slice U8) (hk : k.val.length + 4 ≤ Usize.max) :
    storage_key inst k ⦃ r => key27 r = JAM.ServiceAccount.storageKey (sbytes k) ⦄ := by
  unfold storage_key
  have := key_of_prefix_spec inst hH 4#usize 4294967295#u64 k (by simp) hk
  rw [Spec.Account.storageKey_eq]
  simpa using this

/-- $C(s, \mathcal{E}_4(z) \frown h)$'s hash part. -/
theorem request_key_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (h : Std.Array U8 32#usize) (z : U32) :
    request_key inst h z ⦃ r => key27 r = JAM.ServiceAccount.requestKey (octets32 h) z.val ⦄ := by
  unfold request_key
  step*
  · have hxl : x.val.length = 4 := by
      have := congrArg List.length x_post
      simpa [bytes, Spec.Codec.length_fixed] using this
    rw [hxl, s_post]; simp [Array.to_slice]; scalar_tac
  have hxl : x.val.length = 4 := by
    have := congrArg List.length x_post
    simpa [bytes, Spec.Codec.length_fixed] using this
  step with state_key_hash_spec inst hH (alloc.vec.Vec.deref x1) as ⟨r, hr⟩
  rw [hr, Spec.Account.requestKey_eq]
  congr 1
  have : sbytes (alloc.vec.Vec.deref x1) = bytes x ++ octets32 h := by
    simp [sbytes, bytes, alloc.vec.Vec.deref, x1_post, s_post, octets32, Array.to_slice]
  rw [this, x_post, i_post]
  simp [bytes, UScalar.cast_val_eq]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]

/-! ## Request histories -/

/-- The loop of `encode_slots`: appends $\mathcal{E}_4$ of the timeslots from `i` on. -/
@[step] theorem encode_slots_loop_spec (t : Slice U32) (out : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ t.val.length) (hlen : out.val.length + 4 * (t.val.length - i.val) ≤ Usize.max) :
    encode_slots_loop t out i ⦃ r =>
      bytes r = bytes out ++ ((slotsOf (t.val.drop i.val)).map (JAM.Codec.fixed 4)).flatten ⦄ := by
  unfold encode_slots_loop
  dsimp only
  split
  · have hlt : i.val < t.val.length := by scalar_tac
    step*
    · have := congrArg List.length out1_post
      simp [bytes, Spec.Codec.length_fixed] at this
      simp [bytes] at hlen ⊢
      omega
    · have hb : (t.val[i.val]).val < 2 ^ 64 := by
        have := (t.val[i.val]).hBounds; scalar_tac
      rw [r_post, out1_post, i4_post, i3_post, i2_post]
      simp only [slotsOf, UScalar.cast_val_eq, List.map_drop, List.map_map, bytes]
      rw [Nat.mod_eq_of_lt (by simpa using hb)]
      conv_rhs => rw [List.drop_eq_getElem_cons (l := List.map _ t.val) (by simpa using hlt)]
      simp
  · have : i.val = t.val.length := by scalar_tac
    simp [this, slotsOf]
termination_by t.val.length - i.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}(\updownarrow[\mathcal{E}_4(x) \mid x \leftarrow \mathbf{t}])$. -/
theorem encode_slots_spec (t : Slice U32) (ht : 9 + 4 * t.val.length ≤ Usize.max) :
    encode_slots t ⦃ r => bytes r = JAM.ServiceAccount.encodeSlots (slotsOf t.val) ⦄ := by
  unfold encode_slots
  step*
  · have := congrArg List.length out_post
    have hn := Spec.Codec.length_nat_le i1.val
    simp [bytes] at this
    simp; omega
  · rw [r_post, out_post, Spec.Account.encodeSlots_eq, i1_post]
    simp [bytes, slotsOf, UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (by simpa using Refines.JamCodec.slice_len_lt t)]

/-- The 4-octet little-endian timeslot at `pos`. -/
@[step] theorem slot_at_spec (v : Slice U8) (pos : Usize) (h : pos.val + 4 ≤ v.val.length) :
    slot_at v pos ⦃ r => r.val = PVM.Num.decodeLE (((sbytes v).drop pos.val).take 4) ⦄ := by
  unfold slot_at
  step with Refines.JamCodec.decode_le_spec v pos 4#usize (by simp) (by simpa using h) as ⟨x, hx⟩
  have hlt : x.val < 2 ^ 32 := by
    have := Spec.Codec.decodeLE_lt (((sbytes v).drop pos.val).take 4)
    rw [← hx] at this
    have hl : (((sbytes v).drop pos.val).take 4).length ≤ 4 := by simp
    calc x.val < 256 ^ (((sbytes v).drop pos.val).take 4).length := this
      _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) hl
      _ = 2 ^ 32 := by norm_num
  simp only [WP.spec_ok, UScalar.cast_val_eq]
  rw [← hx]; simp; omega

/-- The timeslot of index `j` of an encoded history. -/
def slotOf (v : List UInt8) (j : Nat) : Nat := PVM.Num.decodeLE ((v.drop (1 + 4 * j)).take 4)

/-- The loop of `decode_slots`: pushes timeslots `i..c`. -/
@[step] theorem decode_slots_loop_spec (v : Slice U8) (c : Usize) (t : alloc.vec.Vec U32) (i : Usize)
    (hc : c.val ≤ 3) (hn : v.val.length = 1 + 4 * c.val) (hi : i.val ≤ c.val) (ht : t.val.length = i.val) :
    decode_slots_loop v c t i ⦃ r =>
      slotsOf r.val = slotsOf t.val ++ (List.range' i.val (c.val - i.val)).map (slotOf (sbytes v)) ⦄ := by
  unfold decode_slots_loop
  split
  · step*
    · simp [t1_post, ht, i4_post]
    · rw [r_post, t1_post, i4_post]
      have e : c.val - i.val = (c.val - (i.val + 1)) + 1 := by scalar_tac
      rw [e, List.range'_succ]
      simp [slotsOf, slotOf, i3_post, i2_post, i1_post]
  · have : i.val = c.val := by scalar_tac
    simp [this]
termination_by c.val - i.val
decreasing_by scalar_decr_tac

/-- The request-history decoder. -/
theorem decode_slots_spec (v : Slice U8) :
    decode_slots v ⦃ r => r.map (fun t => slotsOf t.val) = JAM.ServiceAccount.decodeSlots (sbytes v) ⦄ := by
  rw [Spec.Account.decodeSlots_eq]
  unfold decode_slots
  dsimp only
  by_cases h0 : v.val = []
  · have : v.len = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, h0]
    simp [this, sbytes, h0]
  · obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil h0
    have hb8 : b.val < 256 := by scalar_tac
    have hsb : sbytes v = UInt8.ofNat b.val :: rest.map (fun x => UInt8.ofNat x.val) := by
      simp [sbytes, hbr]
    have htn : (UInt8.ofNat b.val).toNat = b.val := by simp [Nat.mod_eq_of_lt hb8]
    have hlen : v.val.length = rest.length + 1 := by simp [hbr]
    rw [hsb]
    simp only [htn, List.length_cons, List.length_map]
    step*
    all_goals have hc : c.val = b.val := (by
      rw [c_post, i_post]; simp only [hbr, UScalar.cast_val_eq, List.getElem_cons_zero]
      exact Nat.mod_eq_of_lt (by scalar_tac))
    · have hne : v.len.val ≠ i2.val := by
        intro e; exact absurd (UScalar.eq_of_val_eq e) (by simpa using ‹(v.len != i2) = true›)
      have : v.len.val = rest.length + 1 := by simp [Slice.len, hlen]
      split
      · omega
      · rfl
    · have : 3 < c.val := by scalar_tac
      split
      · omega
      · rfl
    · have he : v.val.length = i2.val := by simpa using ‹¬(v.len != i2) = true›
      have h3 : c.val ≤ 3 := by scalar_tac
      split
      swap
      · omega
      simp only [Option.map_some, Option.some.injEq]
      rw [t_post, ← hsb, hc]
      simp [slotsOf, slotOf, List.range_eq_range']

/-! ## Footprints and the threshold balance -/

theorem u32_sat_sub_val (x y : U32) : (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val]
  simp [BitVec.toNat_ofNat]
  scalar_tac

theorem u64_sat_sub_val (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val]
  simp [BitVec.toNat_ofNat]
  scalar_tac

theorem u64_sat_add_val (x y : U64) :
    (core.num.U64.saturating_add x y).val = min (2 ^ 64 - 1) (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val]
  simp [BitVec.toNat_ofNat]
  scalar_tac

/-- $(a_i, a_o)$ after writing a value of length `vlen` under a key of length `klen` whose old value
    has length `old` (GP eq. `deposits`, natural subtraction): jam-lean's `storageWrite` footprint. -/
def writeRes (items octets klen : Nat) (old : Option Nat) (vlen : Nat) : Nat × Nat :=
  let b := match old with
    | some l => (items - 1, octets - (34 + klen + l))
    | none => (items, octets)
  if vlen = 0 then b else (b.1 + 1, b.2 + (34 + klen + vlen))

/-- `write_footprint` computes `writeRes`, or says it does not fit $a_i < 2^{32}$, $a_o < 2^{64}$. -/
theorem write_footprint_spec (items : U32) (octets klen : U64) (old : Option U64) (vlen : U64) :
    write_footprint items octets klen old vlen ⦃ r =>
      let w := writeRes items.val octets.val klen.val (old.map (·.val)) vlen.val
      match r with
      | some p => p.1.val = w.1 ∧ p.2.val = w.2
      | none => 2 ^ 32 ≤ w.1 ∨ 2 ^ 64 ≤ w.2 ⦄ := by
  unfold write_footprint
  have hi := items.hBounds
  have ho := octets.hBounds
  cases old with
  | none =>
    simp only [bind_tc_ok, Option.map_none, writeRes]
    step* <;> simp_all [U32.rMax, U64.rMax, U64.max, U32.max, U64.numBits, U32.numBits] <;> omega
  | some l =>
    simp only [lift, bind_tc_ok, Option.map_some, writeRes]
    have e1 := u32_sat_sub_val items 1#u32
    have e2 := u64_sat_add_val 34#u64 klen
    have e3 := u64_sat_add_val (core.num.U64.saturating_add 34#u64 klen) l
    have e4 := u64_sat_sub_val octets (core.num.U64.saturating_add (core.num.U64.saturating_add 34#u64 klen) l)
    step* <;> simp_all [U32.rMax, U64.rMax, U64.max, U32.max, U64.numBits, U32.numBits] <;> omega

/-- `request_footprint`: unchanged if the request exists, else 2 more items and $81 + z$ more
    octets; or "does not fit". -/
theorem request_footprint_spec (items : U32) (octets : U64) (ex : Bool) (z : U32) :
    request_footprint items octets ex z ⦃ r =>
      let w : Nat × Nat := if ex then (items.val, octets.val) else (items.val + 2, octets.val + (81 + z.val))
      match r with
      | some p => p.1.val = w.1 ∧ p.2.val = w.2
      | none => 2 ^ 32 ≤ w.1 ∨ 2 ^ 64 ≤ w.2 ⦄ := by
  unfold request_footprint
  have hi := items.hBounds
  have ho := octets.hBounds
  have hz := z.hBounds
  step* <;> simp_all [U32.rMax, U64.rMax, U64.max, U32.max, U64.numBits, U32.numBits,
    UScalar.cast_val_eq] <;> omega

/-- $a_t$'s sum: $\mathsf{B}_S + \mathsf{B}_I a_i + \mathsf{B}_L a_o - f$ (natural subtraction), in
    `u128`. -/
theorem threshold_spec (items : U32) (octets gratis : U64) :
    threshold items octets gratis ⦃ r =>
      r.val = 100 + 10 * items.val + 1 * octets.val - gratis.val ⦄ := by
  unfold threshold
  have hi := items.hBounds
  have ho := octets.hBounds
  have hg := gratis.hBounds
  simp only [BASE_DEPOSIT, ITEM_DEPOSIT, BYTE_DEPOSIT]
  step* <;> simp_all [U32.rMax, U64.rMax, U64.max, U32.max, U64.numBits, U32.numBits,
    U128.max, U128.rMax, U128.numBits, UScalar.cast_val_eq] <;> omega

/-! ## Storage -/

/-- $\mathbf{s}[\mathbf{k}]$. -/
theorem storage_get_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (k : Slice U8) (ha : AcctInv a) (hk : k.val.length + 4 ≤ Usize.max) :
    ServiceAccount.storage_get inst a k ⦃ r =>
      r.map bytes = (accountOf a).storageGet (sbytes k) ⦄ := by
  unfold ServiceAccount.storage_get
  step with storage_key_spec inst hH k hk as ⟨key, hkey⟩
  step with sortedMap_get_spec _ key27 bytes key27_keyRefines a.entries key ha.1 as ⟨r, hr⟩
  rw [hr, Spec.Account.storageGet_eq, Std.ExtTreeMap.get?_eq_getElem?, ← hkey]
  rfl

theorem len_of_spec (o : Option (alloc.vec.Vec U8)) :
    len_of o ⦃ r => r.map (·.val) = o.map (fun v => (bytes v).length) ⦄ := by
  unfold len_of
  cases o with
  | none => simp
  | some v =>
    simp only [lift]
    have := Refines.JamCodec.slice_len_lt (alloc.vec.Vec.deref v)
    simp [bytes, UScalar.cast_val_eq, alloc.vec.Vec.len, alloc.vec.Vec.deref] at this ⊢
    exact this

/-- The state-key hash of $\mathbf{k}$ and the footprint after writing $\mathbf{v}$ under it. -/
theorem storage_write_counts_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (k v : Slice U8) (ha : AcctInv a) (hk : k.val.length + 4 ≤ Usize.max) :
    ServiceAccount.storage_write_counts inst a k v ⦃ r =>
      key27 r.1 = JAM.ServiceAccount.storageKey (sbytes k) ∧
      let w := writeRes a.items.val a.octets.val k.val.length
        (((accountOf a).entries.get? (JAM.ServiceAccount.storageKey (sbytes k))).map List.length)
        v.val.length
      match r.2 with
      | some p => p.1.val = w.1 ∧ p.2.val = w.2
      | none => 2 ^ 32 ≤ w.1 ∨ 2 ^ 64 ≤ w.2 ⦄ := by
  unfold ServiceAccount.storage_write_counts
  step with storage_key_spec inst hH k hk as ⟨key, hkey⟩
  step with sortedMap_get_spec _ key27 bytes key27_keyRefines a.entries key ha.1 as ⟨o, ho⟩
  step with len_of_spec o as ⟨old, hold⟩
  have hkl := Refines.JamCodec.slice_len_lt k
  have hvl := Refines.JamCodec.slice_len_lt v
  step*
  step with write_footprint_spec a.items a.octets i1 old i3 as ⟨r, hr⟩
  refine ⟨hkey, ?_⟩
  have e1 : i1.val = k.val.length := by
    rw [i1_post]; simp [UScalar.cast_val_eq, Slice.len]; simpa using hkl
  have e3 : i3.val = v.val.length := by
    rw [i3_post]; simp [UScalar.cast_val_eq, Slice.len]; simpa using hvl
  have eo : old.map (·.val) =
      ((accountOf a).entries.get? (JAM.ServiceAccount.storageKey (sbytes k))).map List.length := by
    rw [hold, ← hkey, Std.ExtTreeMap.get?_eq_getElem?]
    show _ = ((sortedMap key27 bytes a.entries)[key27 key]?).map List.length
    rw [← ho]; cases o <;> simp
  rw [e1, e3, eo] at hr
  exact hr

@[simp] theorem length_sbytes (s : Slice U8) : (sbytes s).length = s.val.length := by simp [sbytes]

/-- `writeRes` is the footprint jam-lean's `storageWrite` gives. -/
theorem writeRes_eq (a : ServiceAccount) (k v : List UInt8) :
    writeRes a.items.val a.octets.val k.length
        (((accountOf a).entries.get? (JAM.ServiceAccount.storageKey k)).map List.length) v.length =
      (((accountOf a).storageWrite k v).items, ((accountOf a).storageWrite k v).octets) := by
  rw [Spec.Account.storageWrite_eq]
  unfold writeRes Spec.Account.writeBase
  cases (accountOf a).entries.get? (JAM.ServiceAccount.storageKey k) <;>
    by_cases hv : v.length = 0 <;> simp [hv, accountOf]

/-- Sets the entry `key` to $\mathbf{v}$ (or removes it for an empty $\mathbf{v}$) and the footprint. -/
theorem storage_commit_spec (a : ServiceAccount) (key : Key27) (v : Slice U8) (items : U32)
    (octets : U64) (ha : AcctInv a) (hcap : a.entries.val.length < Usize.max) :
    ServiceAccount.storage_commit a key v items octets ⦃ a' =>
      accountOf a' = { accountOf a with
        entries := if v.val.length = 0 then (accountOf a).entries.erase (key27 key)
          else (accountOf a).entries.insert (key27 key) (sbytes v),
        items := items.val, octets := octets.val } ∧ AcctInv a' ⦄ := by
  unfold ServiceAccount.storage_commit
  dsimp only
  by_cases h0 : v.len = 0#usize
  · have hv0 : v.val.length = 0 := by
      have := congrArg (fun x : Usize => x.val) h0
      simp only [Slice.len_val] at this
      simpa using this
    rw [if_pos h0]
    step with sortedMap_remove_spec _ key27 bytes key27_keyRefines _ cloneTotal_vec_u8 a.entries key
      ha.1 as ⟨r, sm, _, hsm, hinv⟩
    refine ⟨?_, hinv, ha.2⟩
    simp [accountOf, hv0, hsm]
  · have hv0 : v.val.length ≠ 0 := by
      intro e; apply h0; apply UScalar.eq_of_val_eq; simp [e]
    rw [if_neg h0]
    step with extend_from_slice_u8_spec (alloc.vec.Vec.new U8) v (by simp) as ⟨val, hval⟩
    step with sortedMap_insert_spec _ key27 bytes key27_keyRefines a.entries key val ha.1 hcap
      as ⟨sm, hsm, hinv⟩
    refine ⟨?_, hinv, ha.2⟩
    simp [accountOf, hv0, hsm, hval, sbytes, bytes]

/-- The account after $\Omega_W$ writes $\mathbf{v}$ under $\mathbf{k}$: either `true` and jam-lean's
    `storageWrite`, or `false`, the account unchanged, and jam-lean's result has $a_i \ge 2^{32}$ or
    $a_o \ge 2^{64}$ (so $\Omega_W$ answers FULL there). -/
theorem storage_write_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (k v : Slice U8) (ha : AcctInv a) (hk : k.val.length + 4 ≤ Usize.max)
    (hcap : a.entries.val.length < Usize.max) :
    ServiceAccount.storage_write inst a k v ⦃ r =>
      (r.1 = true ∧ accountOf r.2 = (accountOf a).storageWrite (sbytes k) (sbytes v) ∧ AcctInv r.2) ∨
      (r.1 = false ∧ r.2 = a ∧
        (2 ^ 32 ≤ ((accountOf a).storageWrite (sbytes k) (sbytes v)).items ∨
         2 ^ 64 ≤ ((accountOf a).storageWrite (sbytes k) (sbytes v)).octets)) ⦄ := by
  unfold ServiceAccount.storage_write
  step with storage_write_counts_spec inst hH a k v ha hk as ⟨key, c, hkey, hc⟩
  have hw := writeRes_eq a (sbytes k) (sbytes v)
  simp only [length_sbytes] at hw
  rw [hw] at hc
  cases c with
  | none =>
    simp only [WP.spec_ok]
    right; exact ⟨trivial, trivial, hc⟩
  | some p =>
    obtain ⟨i, o⟩ := p
    obtain ⟨hi, ho⟩ := hc
    step with storage_commit_spec a key v i o ha hcap as ⟨a', ha', hinv⟩
    left
    refine ⟨?_, hinv.1, hinv.2⟩
    rw [ha', hi, ho, Spec.Account.storageWrite_eq, ← hkey]
    by_cases hv : v.val.length = 0
    · simp [hv]
    · simp [hv]

/-! ## Requests -/

theorem accountOf_entries (a : ServiceAccount) :
    (accountOf a).entries = sortedMap key27 bytes a.entries := rfl

theorem accountOf_preimages (a : ServiceAccount) :
    (accountOf a).preimages = sortedMap octets32 bytes a.preimages := rfl

theorem sbytes_deref (v : alloc.vec.Vec U8) : sbytes (alloc.vec.Vec.deref v) = bytes v := by
  simp [sbytes, bytes, alloc.vec.Vec.deref]

/-- $\mathbf{l}[h, z]$. -/
theorem request_get_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U64) (ha : AcctInv a) :
    ServiceAccount.request_get inst a h z ⦃ r =>
      r.map (fun t => slotsOf t.val) = (accountOf a).requestGet (octets32 h) z.val ⦄ := by
  unfold ServiceAccount.request_get
  simp only [REQUEST_LEN_BOUND]
  rw [Spec.Account.requestGet_eq]
  step*
  · rw [if_neg (by scalar_tac)]; rfl
  · rename_i hz
    have hz' : z.val < 2 ^ 32 - 2 := by scalar_tac
    have hcast : i1.val = z.val := by
      rw [i1_post]; simp [UScalar.cast_val_eq]; omega
    step with request_key_spec inst hH h i1 as ⟨k, hk⟩
    step with sortedMap_get_spec _ key27 bytes key27_keyRefines a.entries k ha.1 as ⟨o, ho⟩
    rw [if_pos hz', Std.ExtTreeMap.get?_eq_getElem?]
    rw [accountOf_entries, ← hcast, ← hk, ← ho]
    cases o with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.bind_some]
      have := decode_slots_spec (alloc.vec.Vec.deref v)
      rw [sbytes_deref] at this
      exact this

/-- Whether $\mathbf{l}[h, z]$ is defined. -/
theorem request_exists_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U32) (ha : AcctInv a) :
    ServiceAccount.request_exists inst a h z ⦃ r =>
      r = ((accountOf a).requestGet (octets32 h) z.val).isSome ⦄ := by
  unfold ServiceAccount.request_exists
  step*
  step with request_get_spec inst hH a h i ha as ⟨o, ho⟩
  have hi : i.val = z.val := by rw [i_post]; simp [UScalar.cast_val_eq]; scalar_tac
  rw [hi] at ho
  rw [← ho]
  cases o <;> simp

/-- The state-key hash of $(h, z)$ and the footprint after setting $\mathbf{l}[h, z]$. -/
theorem request_set_counts_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U32) (ha : AcctInv a) :
    ServiceAccount.request_set_counts inst a h z ⦃ r =>
      key27 r.1 = JAM.ServiceAccount.requestKey (octets32 h) z.val ∧
      let ex := ((accountOf a).requestGet (octets32 h) z.val).isSome
      let w : Nat × Nat :=
        if ex then (a.items.val, a.octets.val) else (a.items.val + 2, a.octets.val + (81 + z.val))
      match r.2 with
      | some p => p.1.val = w.1 ∧ p.2.val = w.2
      | none => 2 ^ 32 ≤ w.1 ∨ 2 ^ 64 ≤ w.2 ⦄ := by
  unfold ServiceAccount.request_set_counts
  step with request_exists_spec inst hH a h z ha as ⟨ex, hex⟩
  step with request_key_spec inst hH h z as ⟨k, hk⟩
  step with request_footprint_spec a.items a.octets ex z as ⟨o, ho⟩
  rw [← hex]
  exact ⟨hk, ho⟩

/-- Sets the entry `key` to the encoded history and the footprint. -/
theorem request_commit_spec (a : ServiceAccount) (key : Key27) (t : Slice U32) (items : U32)
    (octets : U64) (ha : AcctInv a) (hcap : a.entries.val.length < Usize.max)
    (ht : 9 + 4 * t.val.length ≤ Usize.max) :
    ServiceAccount.request_commit a key t items octets ⦃ a' =>
      accountOf a' = { accountOf a with
        entries := (accountOf a).entries.insert (key27 key)
          (JAM.ServiceAccount.encodeSlots (slotsOf t.val)),
        items := items.val, octets := octets.val } ∧ AcctInv a' ⦄ := by
  unfold ServiceAccount.request_commit
  step with encode_slots_spec t ht as ⟨v, hv⟩
  step with sortedMap_insert_spec _ key27 bytes key27_keyRefines a.entries key v ha.1 hcap
    as ⟨sm, hsm, hinv⟩
  refine ⟨?_, hinv, ha.2⟩
  simp only [accountOf, hsm, hv]

/-- The account with $\mathbf{l}[h, z]$ set to `t`: either `true` and jam-lean's `requestSet`, or
    `false`, the account unchanged, and jam-lean's result has $a_i \ge 2^{32}$ or $a_o \ge 2^{64}$. -/
theorem request_set_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U32) (t : Slice U32) (ha : AcctInv a)
    (hcap : a.entries.val.length < Usize.max) (ht : 9 + 4 * t.val.length ≤ Usize.max) :
    ServiceAccount.request_set inst a h z t ⦃ r =>
      (r.1 = true ∧
        accountOf r.2 = (accountOf a).requestSet (octets32 h) z.val (slotsOf t.val) ∧ AcctInv r.2) ∨
      (r.1 = false ∧ r.2 = a ∧
        (2 ^ 32 ≤ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)).items ∨
         2 ^ 64 ≤ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)).octets)) ⦄ := by
  unfold ServiceAccount.request_set
  step with request_set_counts_spec inst hH a h z ha as ⟨key, c, hkey, hc⟩
  rw [Spec.Account.requestSet_eq]
  cases c with
  | none =>
    simp only [WP.spec_ok]
    right
    refine ⟨trivial, trivial, ?_⟩
    by_cases hx : ((accountOf a).requestGet (octets32 h) z.val).isSome <;> simp_all [accountOf]
  | some p =>
    obtain ⟨i, o⟩ := p
    obtain ⟨hi, ho⟩ := hc
    step with request_commit_spec a key t i o ha hcap ht as ⟨a', ha', hinv⟩
    left
    refine ⟨?_, hinv.1, hinv.2⟩
    rw [ha', hi, ho, ← hkey]
    by_cases hx : ((accountOf a).requestGet (octets32 h) z.val).isSome <;> simp_all [accountOf]

/-- The account with $(h, z)$ removed from $\mathbf{l}$: jam-lean's `requestErase`. -/
theorem request_erase_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U32) (ha : AcctInv a) :
    ServiceAccount.request_erase inst a h z ⦃ r =>
      accountOf r = (accountOf a).requestErase (octets32 h) z.val ∧ AcctInv r ⦄ := by
  unfold ServiceAccount.request_erase
  rw [Spec.Account.requestErase_eq]
  step with request_exists_spec inst hH a h z ha as ⟨ex, hex⟩
  split
  · rename_i hb
    rw [hb] at hex
    step with request_key_spec inst hH h z as ⟨k, hk⟩
    step with sortedMap_remove_spec _ key27 bytes key27_keyRefines _ cloneTotal_vec_u8 a.entries k
      ha.1 as ⟨r, sm, _, hsm, hinv⟩
    have e1 := u32_sat_sub_val a.items 2#u32
    have e3 := u64_sat_sub_val a.octets
    simp only [lift]
    step*
    refine ⟨?_, hinv, ha.2⟩
    rw [if_pos hex.symm]
    simp [accountOf, hsm, hk, e1, e3, i2_post, UScalar.cast_val_eq]
    scalar_tac
  · rename_i hb
    have : ((accountOf a).requestGet (octets32 h) z.val).isSome = false := by simpa [hb] using hex.symm
    rw [if_neg (by simp [this])]
    simp only [WP.spec_ok, true_and]
    exact ha

/-! ## Historical lookup, threshold balance, effective supervisor -/

/-- $I(\mathbf{l}, t)$. -/
theorem available_at_spec (l : Slice U32) (t : U32) :
    available_at l t ⦃ b => b = JAM.ServiceAccount.availableAt (slotsOf l.val) t.val ⦄ := by
  unfold available_at
  rw [Spec.Account.availableAt_eq]
  have hlv : l.len.val = l.val.length := by simp
  have ne : ∀ k : Usize, l.val.length ≠ k.val → ¬ l.len = k := fun k hk e => hk (by rw [← hlv, e])
  have eq : ∀ k : Usize, l.val.length = k.val → l.len = k := fun k hk => UScalar.eq_of_val_eq (by rw [hlv, hk])
  by_cases h1 : l.val.length = 1
  · simp only [eq 1#usize (by simp [h1]), ↓reduceIte]
    step*; simp_all [slotsOf]
  by_cases h2 : l.val.length = 2
  · simp only [ne 1#usize (by simp [h2]), eq 2#usize (by simp [h2]), ↓reduceIte]
    step* <;> simp_all [slotsOf]
  by_cases h3 : l.val.length = 3
  · simp only [ne 1#usize (by simp [h3]), ne 2#usize (by simp [h3]), eq 3#usize (by simp [h3]),
      ↓reduceIte]
    step* <;> simp_all [slotsOf]
  simp only [ne 1#usize (by simpa using h1), ne 2#usize (by simpa using h2),
    ne 3#usize (by simpa using h3), ↓reduceIte]
  simp [slotsOf, h1, h2, h3]

/-- $a_t$. -/
theorem min_balance_spec (a : ServiceAccount) :
    ServiceAccount.min_balance a ⦃ r => r.val = (accountOf a).minBalance ⦄ := by
  unfold ServiceAccount.min_balance
  step with threshold_spec a.items a.octets a.gratis as ⟨r, hr⟩
  rw [hr, Spec.Account.minBalance_eq]
  rfl

/-- $\Lambda(a, t, h)$. -/
theorem historical_lookup_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : ServiceAccount) (t : U32) (h : Std.Array U8 32#usize) (ha : AcctInv a) :
    ServiceAccount.historical_lookup inst a t h ⦃ r =>
      r.map bytes = (accountOf a).historicalLookup t.val (octets32 h) ⦄ := by
  unfold ServiceAccount.historical_lookup
  rw [Spec.Account.historicalLookup_eq, accountOf_preimages, Std.ExtTreeMap.get?_eq_getElem?]
  step with sortedMap_get_spec _ octets32 bytes octets32_keyRefines a.preimages h ha.2 as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some p =>
    simp only [Option.map_some]
    have hpl := Refines.JamCodec.slice_len_lt (alloc.vec.Vec.deref p)
    step*
    step with request_get_spec inst hH a h i1 ha as ⟨ol, hol⟩
    have hi1 : i1.val = (bytes p).length := by
      rw [i1_post]; simp [UScalar.cast_val_eq, alloc.vec.Vec.len, bytes]
      simpa [alloc.vec.Vec.deref] using hpl
    rw [hi1] at hol
    rw [← hol]
    cases ol with
    | none => simp
    | some l =>
      simp only [Option.map_some]
      step with available_at_spec (alloc.vec.Vec.deref l) t as ⟨b, hb⟩
      rw [hb]
      split <;> simp_all [alloc.vec.Vec.deref]

/-- The effective supervisor. -/
theorem effective_supervisor_spec (d : jam_collections.SortedMap U32 ServiceAccount) (s : U32)
    (hd : MapInv u32Nat d) :
    effective_supervisor d s ⦃ r => r.val = JAM.effectiveSupervisor (accountsOf d) s.val ⦄ := by
  unfold effective_supervisor
  rw [Spec.Account.effectiveSupervisor_eq, Std.ExtTreeMap.get?_eq_getElem?]
  step with sortedMap_get_spec _ u32Nat accountOf u32_keyRefines d s hd as ⟨o, ho⟩
  simp only [accountsOf]
  rw [show (sortedMap u32Nat accountOf d)[s.val]? = (sortedMap u32Nat accountOf d)[u32Nat s]? from rfl,
    ← ho]
  cases o with
  | none => simp
  | some a =>
    simp only [Option.map_some]
    step with sortedMap_get_spec _ u32Nat accountOf u32_keyRefines d a.supervisor hd as ⟨o1, ho1⟩
    rw [Std.ExtTreeMap.get?_eq_getElem?,
      show (accountOf a).supervisor = u32Nat a.supervisor from rfl, ← ho1]
    cases o1 with
    | none => simp
    | some su =>
      simp only [Option.map_some]
      split <;> rename_i hc
      · simp [accountOf, hc, u32Nat]
      · have : ¬ su.created.val = a.supervisor_created.val := fun e => hc (UScalar.eq_of_val_eq e)
        simp [accountOf, this]

/-! ## Witnesses: the hash hypothesis is satisfiable, and the theorems apply to it -/

/-- The `Blake2b256` instance computing jam-lean's own Blake2b-256 (`Bridge.model`). -/
def modelHasher : jam_hash.Blake2b256 Unit := { hash256 := Bridge.model }

/-- `storage_write_spec` at the model hash: `HashRefines` is satisfiable, so the theorem is not
    vacuous. -/
theorem storage_write_model (a : ServiceAccount) (k v : Slice U8) (ha : AcctInv a)
    (hk : k.val.length + 4 ≤ Usize.max) (hcap : a.entries.val.length < Usize.max) :
    ServiceAccount.storage_write modelHasher a k v ⦃ r =>
      (r.1 = true ∧ accountOf r.2 = (accountOf a).storageWrite (sbytes k) (sbytes v) ∧ AcctInv r.2) ∨
      (r.1 = false ∧ r.2 = a ∧
        (2 ^ 32 ≤ ((accountOf a).storageWrite (sbytes k) (sbytes v)).items ∨
         2 ^ 64 ≤ ((accountOf a).storageWrite (sbytes k) (sbytes v)).octets)) ⦄ :=
  storage_write_spec modelHasher hashRefines_model a k v ha hk hcap

/-- `request_set_spec` at the model hash. -/
theorem request_set_model (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U32) (t : Slice U32)
    (ha : AcctInv a) (hcap : a.entries.val.length < Usize.max)
    (ht : 9 + 4 * t.val.length ≤ Usize.max) :
    ServiceAccount.request_set modelHasher a h z t ⦃ r =>
      (r.1 = true ∧
        accountOf r.2 = (accountOf a).requestSet (octets32 h) z.val (slotsOf t.val) ∧ AcctInv r.2) ∨
      (r.1 = false ∧ r.2 = a ∧
        (2 ^ 32 ≤ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)).items ∨
         2 ^ 64 ≤ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)).octets)) ⦄ :=
  request_set_spec modelHasher hashRefines_model a h z t ha hcap ht

/-- `historical_lookup_spec` at the model hash. -/
theorem historical_lookup_model (a : ServiceAccount) (t : U32) (h : Std.Array U8 32#usize)
    (ha : AcctInv a) :
    ServiceAccount.historical_lookup modelHasher a t h ⦃ r =>
      r.map bytes = (accountOf a).historicalLookup t.val (octets32 h) ⦄ :=
  historical_lookup_spec modelHasher hashRefines_model a t h ha

/-! ## The proved Blake2b: `jam_hash::Blake2b` discharges the hash hypothesis by theorem -/

/-- `storage_write_spec` at `jam_hash::Blake2b`, with no hash hypothesis left. -/
theorem storage_write_blake2b (a : ServiceAccount) (k v : Slice U8) (ha : AcctInv a)
    (hk : k.val.length + 4 ≤ Usize.max) (hcap : a.entries.val.length < Usize.max) :
    ServiceAccount.storage_write jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 a k v ⦃ r =>
      (r.1 = true ∧ accountOf r.2 = (accountOf a).storageWrite (sbytes k) (sbytes v) ∧ AcctInv r.2) ∨
      (r.1 = false ∧ r.2 = a ∧
        (2 ^ 32 ≤ ((accountOf a).storageWrite (sbytes k) (sbytes v)).items ∨
         2 ^ 64 ≤ ((accountOf a).storageWrite (sbytes k) (sbytes v)).octets)) ⦄ :=
  storage_write_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines a k v ha hk hcap

/-- `request_set_spec` at `jam_hash::Blake2b`. -/
theorem request_set_blake2b (a : ServiceAccount) (h : Std.Array U8 32#usize) (z : U32)
    (t : Slice U32) (ha : AcctInv a) (hcap : a.entries.val.length < Usize.max)
    (ht : 9 + 4 * t.val.length ≤ Usize.max) :
    ServiceAccount.request_set jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 a h z t ⦃ r =>
      (r.1 = true ∧
        accountOf r.2 = (accountOf a).requestSet (octets32 h) z.val (slotsOf t.val) ∧ AcctInv r.2) ∨
      (r.1 = false ∧ r.2 = a ∧
        (2 ^ 32 ≤ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)).items ∨
         2 ^ 64 ≤ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)).octets)) ⦄ :=
  request_set_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines a h z t ha hcap ht

/-- `historical_lookup_spec` at `jam_hash::Blake2b`. -/
theorem historical_lookup_blake2b (a : ServiceAccount) (t : U32) (h : Std.Array U8 32#usize)
    (ha : AcctInv a) :
    ServiceAccount.historical_lookup jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 a t h ⦃ r =>
      r.map bytes = (accountOf a).historicalLookup t.val (octets32 h) ⦄ :=
  historical_lookup_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines a t h ha

end Refines.JamAccount
