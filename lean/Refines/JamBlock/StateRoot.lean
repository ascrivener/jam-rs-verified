import Refines.JamBlock.Serialize
import Bridge.JamBlockState
import Bridge.JamSafrole
import Refines.JamHistory

/-! # The state root $M_\sigma(\sigma)$ (`crates/jam-block/src/serialize.rs`: `serialize_state`, `state_root`)

The remaining components ($C(3)$ with the belt, $C(4)$, the service part of $C(13)$), the assembly of
$T(\sigma)$ from the Rust `State`, and its Merkle root, proved equal to jam-lean's `JAM.State.serialize`
and `JAM.State.root` of `Bridge.Block.stateOf`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StateRoot

open jam_block jam_block.serialize Bridge Bridge.Account Bridge.JamCollections Spec.StateSerialize
open Refines.JamBlock.Serialize

/-! ## $C(4)$: $\gamma$ -/

theorem encode_tickets_loop_spec (t : Slice jam_codec.Ticket) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq JAM.Ticket.encode ((t.val.drop i.val).map ticket)).length ≤
      Usize.max) :
    encode_tickets_loop t out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq JAM.Ticket.encode ((t.val.drop i.val).map ticket) ⦄ := by
  unfold encode_tickets_loop
  dsimp only
  split
  · have hi : i.val < t.val.length := by scalar_tac
    have hd : t.val.drop i.val = t.val[i.val] :: t.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, List.map_cons, seq_length_cons] at hlen
    rw [hd, List.map_cons, Spec.Codec.seq_cons]
    step as ⟨v, hv⟩
    simp only [← hv] at hlen ⊢
    step with Refines.JamCodec.ticket_encode_refines v out (by dsimp only; omega) as ⟨out1, h1p⟩
    have l1 := Refines.JamCodec.bytes_length_of h1p
    step as ⟨i2, hi2⟩
    have h2 := encode_tickets_loop_spec t out1 i2 (by rw [hi2]; omega)
    step with h2 as ⟨out2, h2p⟩
    rw [h2p, h1p, hi2, List.append_assoc]
  · have : t.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by t.val.length - i.val
decreasing_by scalar_decr_tac

theorem encode_tickets_spec (t : Slice jam_codec.Ticket) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.seq JAM.Ticket.encode (t.val.map ticket)).length ≤ Usize.max) :
    encode_tickets t out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq JAM.Ticket.encode (t.val.map ticket) ⦄ := by
  unfold encode_tickets
  simpa using encode_tickets_loop_spec t out 0#usize (by simpa using hlen)

theorem alist_key336 (k : Std.Array U8 336#usize) : alist k = key336 k := by
  simp [alist, key336]

theorem keys_alist (ks : List (Std.Array U8 336#usize)) :
    ks.map alist = ks.map key336 := List.map_congr_left (fun k _ => alist_key336 k)

theorem seq_alist_hash (ks : List (Std.Array U8 32#usize)) :
    JAM.Codec.seq id (ks.map alist) = JAM.Codec.seq hashList ks := by
  rw [seq_map_comp]; rfl

/-- $C(4)$: $\gamma$, given as its parts (`Spec.StateSerialize.gamma_eq`). -/
def gammaEnc (pending : List (Std.Array U8 336#usize)) (ring : Slice U8) (sk : jam_safrole.SealKeys)
    (acc : List jam_codec.Ticket) : List UInt8 :=
  JAM.Serialize.keys (pending.map alist) ++ sbytes ring ++ sealEnc (Bridge.JamSafrole.sealKeys sk) ++
    JAM.Codec.varSeq JAM.Ticket.encode (acc.map ticket)

theorem encode_gamma_spec (pending : Slice (Std.Array U8 336#usize)) (ring : Slice U8)
    (sk : jam_safrole.SealKeys) (acc : Slice jam_codec.Ticket) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (gammaEnc pending.val ring sk acc.val).length ≤ Usize.max) :
    encode_gamma pending ring sk acc out ⦃ out' =>
      bytes out' = bytes out ++ gammaEnc pending.val ring sk acc.val ⦄ := by
  unfold encode_gamma
  have hacc : JAM.Codec.varSeq JAM.Ticket.encode (acc.val.map ticket) =
      JAM.Codec.nat acc.val.length ++ JAM.Codec.seq JAM.Ticket.encode (acc.val.map ticket) := by
    rw [Spec.Codec.varSeq_eq, List.length_map]
  simp only [gammaEnc, keys_alist, hacc, List.length_append] at hlen ⊢
  step with keys_spec pending out (by omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  step with extend_from_slice_u8_spec o1 ring (by simp [sbytes] at hlen; omega) as ⟨o2, h2⟩
  have b2 : bytes o2 = bytes o1 ++ sbytes ring := by simp [h2, sbytes]
  have l2 : o2.val.length = o1.val.length + (sbytes ring).length := by simp [h2, sbytes]
  -- the sk-key part
  have hseal : ∀ (o : alloc.vec.Vec U8), o.val.length + (sealEnc (Bridge.JamSafrole.sealKeys sk)).length ≤
      Usize.max →
      (match sk with
        | jam_safrole.SealKeys.Tickets t => do
          let out4 ← jam_codec.encode_nat 0#u64 o
          encode_tickets (alloc.vec.Vec.deref t) out4
        | jam_safrole.SealKeys.Keys k => do
          let out4 ← jam_codec.encode_nat 1#u64 o
          put_seq ArrayU832.Insts.Jam_blockSerializeComponent (alloc.vec.Vec.deref k) out4) ⦃ o' =>
        bytes o' = bytes o ++ sealEnc (Bridge.JamSafrole.sealKeys sk) ⦄ := by
    intro o ho
    cases sk with
    | Tickets t =>
      simp only [Bridge.JamSafrole.sealKeys, sealEnc, List.length_append] at ho ⊢
      step with Refines.JamCodec.encode_nat_spec_fit 0#u64 o (by show _ + (JAM.Codec.nat 0).length ≤ _; omega) as ⟨p1, q1⟩
      have m1 := Refines.JamCodec.bytes_length_of q1
      have hd : (alloc.vec.Vec.deref t).val = t.val := by simp [alloc.vec.Vec.deref]
      step with encode_tickets_spec (alloc.vec.Vec.deref t) p1
        (by rw [hd]; omega) as ⟨p2, q2⟩
      rw [q2, q1, hd]; simp [List.append_assoc]
    | Keys k =>
      simp only [Bridge.JamSafrole.sealKeys, sealEnc, seq_alist_hash, List.length_append] at ho ⊢
      step with Refines.JamCodec.encode_nat_spec_fit 1#u64 o (by show _ + (JAM.Codec.nat 1).length ≤ _; omega) as ⟨p1, q1⟩
      have m1 := Refines.JamCodec.bytes_length_of q1
      have hd : (alloc.vec.Vec.deref k).val = k.val := by simp [alloc.vec.Vec.deref]
      step with put_seq_spec _ _ _ hash_comp (alloc.vec.Vec.deref k) p1 (fun _ _ => trivial)
        (by rw [hd]; omega) as ⟨p2, q2⟩
      rw [q2, q1, hd]; simp [List.append_assoc]
  step with hseal o2 (by omega) as ⟨o3, h3⟩
  have l3 := Refines.JamCodec.bytes_length_of h3
  step as ⟨n, hn⟩
  have hnv : n.val = acc.val.length := by
    rw [hn, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Refines.JamCodec.slice_len_lt acc)
  step with Refines.JamCodec.encode_nat_spec_fit n o3 (by rw [hnv]; omega) as ⟨o4, h4⟩
  have l4 := Refines.JamCodec.bytes_length_of h4
  step with encode_tickets_spec acc o4 (by rw [hnv] at l4; omega) as ⟨o5, h5⟩
  rw [h5, h4, h3, b2, h1, hnv]
  simp [List.append_assoc]

/-! ## $C(13)$: the service records -/

theorem serviceRecord_srec (r : jam_statistics.ServiceRecord) : JAM.Serialize.serviceRecord (srec r) =
    JAM.Codec.nat r.provided_count.val ++ JAM.Codec.nat r.provided_size.val ++
      JAM.Codec.nat r.refinement_count.val ++ JAM.Codec.nat r.refinement_gas.val ++
      JAM.Codec.nat r.imports.val ++ JAM.Codec.nat r.xt_count.val ++ JAM.Codec.nat r.xt_size.val ++
      JAM.Codec.nat r.exports.val ++ JAM.Codec.nat r.acc_count.val ++ JAM.Codec.nat r.acc_transfers.val ++
      JAM.Codec.nat r.acc_gas.val := by
  simp [serviceRecord_eq, srec]

theorem encode_service_record_spec (r : jam_statistics.ServiceRecord) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Serialize.serviceRecord (srec r)).length ≤ Usize.max) :
    encode_service_record r out ⦃ out' => bytes out' = bytes out ++ JAM.Serialize.serviceRecord (srec r) ⦄ := by
  unfold encode_service_record
  simp only [serviceRecord_srec, List.length_append] at hlen ⊢
  have h1 := Refines.JamCodec.encode_nat_spec_fit r.provided_count out (by omega)
  step with h1 as ⟨o1, p1⟩
  have l1 := Refines.JamCodec.bytes_length_of p1
  have h2 := Refines.JamCodec.encode_nat_spec_fit r.provided_size o1 (by simp only [l1]; omega)
  step with h2 as ⟨o2, p2⟩
  have l2 := Refines.JamCodec.bytes_length_of p2
  have h3 := Refines.JamCodec.encode_nat_spec_fit r.refinement_count o2 (by simp only [l2]; omega)
  step with h3 as ⟨o3, p3⟩
  have l3 := Refines.JamCodec.bytes_length_of p3
  have h4 := Refines.JamCodec.encode_nat_spec_fit r.refinement_gas o3 (by simp only [l3]; omega)
  step with h4 as ⟨o4, p4⟩
  have l4 := Refines.JamCodec.bytes_length_of p4
  have h5 := Refines.JamCodec.encode_nat_spec_fit r.imports o4 (by simp only [l4]; omega)
  step with h5 as ⟨o5, p5⟩
  have l5 := Refines.JamCodec.bytes_length_of p5
  have h6 := Refines.JamCodec.encode_nat_spec_fit r.xt_count o5 (by simp only [l5]; omega)
  step with h6 as ⟨o6, p6⟩
  have l6 := Refines.JamCodec.bytes_length_of p6
  have h7 := Refines.JamCodec.encode_nat_spec_fit r.xt_size o6 (by simp only [l6]; omega)
  step with h7 as ⟨o7, p7⟩
  have l7 := Refines.JamCodec.bytes_length_of p7
  have h8 := Refines.JamCodec.encode_nat_spec_fit r.exports o7 (by simp only [l7]; omega)
  step with h8 as ⟨o8, p8⟩
  have l8 := Refines.JamCodec.bytes_length_of p8
  have h9 := Refines.JamCodec.encode_nat_spec_fit r.acc_count o8 (by simp only [l8]; omega)
  step with h9 as ⟨o9, p9⟩
  have l9 := Refines.JamCodec.bytes_length_of p9
  have h10 := Refines.JamCodec.encode_nat_spec_fit r.acc_transfers o9 (by simp only [l9]; omega)
  step with h10 as ⟨o10, p10⟩
  have l10 := Refines.JamCodec.bytes_length_of p10
  have h11 := Refines.JamCodec.encode_nat_spec_fit r.acc_gas o10 (by simp only [l10]; omega)
  step with h11 as ⟨o11, p11⟩
  rw [p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1]
  simp [List.append_assoc]

/-- A service-statistics entry's encoding. -/
def svcEntryEnc (e : jam_collections.Entry Std.U32 jam_statistics.ServiceRecord) : List UInt8 :=
  JAM.Codec.fixed 4 e.key.val ++ JAM.Serialize.serviceRecord (srec e.value)

theorem service_stats_loop_spec (out : alloc.vec.Vec U8)
    (z : Slice (jam_collections.Entry Std.U32 jam_statistics.ServiceRecord)) (j : Usize)
    (hlen : out.val.length + (JAM.Codec.seq svcEntryEnc (z.val.drop j.val)).length ≤ Usize.max) :
    encode_service_stats_loop out z j ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq svcEntryEnc (z.val.drop j.val) ⦄ := by
  unfold encode_service_stats_loop
  dsimp only
  split
  · have hi : j.val < z.val.length := by scalar_tac
    have hd : z.val.drop j.val = z.val[j.val] :: z.val.drop (j.val + 1) := List.drop_eq_getElem_cons hi
    rw [hd, seq_length_cons] at hlen
    rw [hd, Spec.Codec.seq_cons]
    step as ⟨e, he⟩
    simp only [← he] at hlen ⊢
    simp only [svcEntryEnc, List.length_append, Spec.Codec.length_fixed] at hlen
    step as ⟨c, hc⟩
    have hcv : c.val = e.key.val := by rw [hc]; exact Refines.JamCodec.cast_u64_val _ (by decide)
    step with Refines.JamCodec.encode_fixed_spec 4#usize c out (by simp; omega) as ⟨o1, h1⟩
    have l1 := Refines.JamCodec.bytes_length_of h1
    rw [Spec.Codec.length_fixed] at l1
    step with encode_service_record_spec e.value o1 (by omega) as ⟨o2, h2⟩
    have l2 := Refines.JamCodec.bytes_length_of h2
    step as ⟨j1, hj1⟩
    have h3 := service_stats_loop_spec o2 z j1 (by rw [hj1]; omega)
    step with h3 as ⟨o3, h3p⟩
    rw [h3p, h2, h1, hj1, hcv]
    simp [svcEntryEnc, List.append_assoc]
  · have : z.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by z.val.length - j.val
decreasing_by scalar_decr_tac

/-- The bytes `encode_service_stats` appends: $\updownarrow[(\mathcal{E}_4(s), \mathcal{E}(\pi_S[s]))]$. -/
def serviceStatsEnc (z : Std.ExtTreeMap Nat JAM.ServiceRecord) : List UInt8 :=
  JAM.Codec.varSeq (fun (k, r) => JAM.Codec.fixed 4 k ++ JAM.Serialize.serviceRecord r) z.toList

theorem encode_service_stats_spec (z : jam_collections.SortedMap Std.U32 jam_statistics.ServiceRecord)
    (hz : MapInv u32Nat z) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (serviceStatsEnc (sortedMap u32Nat srec z)).length ≤ Usize.max) :
    encode_service_stats z out ⦃ out' =>
      bytes out' = bytes out ++ serviceStatsEnc (sortedMap u32Nat srec z) ⦄ := by
  unfold encode_service_stats
  have hzl : (sortedMap u32Nat srec z).toList = z.val.map (entry u32Nat srec) := sortedMap_toList _ _ z hz
  have hv : serviceStatsEnc (sortedMap u32Nat srec z) =
      JAM.Codec.nat z.val.length ++ JAM.Codec.seq svcEntryEnc z.val := by
    rw [serviceStatsEnc, hzl, Spec.Codec.varSeq_map_comp, Spec.Codec.varSeq_eq]; rfl
  simp only [hv, List.length_append] at hlen ⊢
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
  have h5 := Refines.JamCodec.encode_nat_spec_fit n out (by rw [hnv]; omega)
  step with h5 as ⟨o5, h5p⟩
  have l5 := Refines.JamCodec.bytes_length_of h5p
  have h6 := service_stats_loop_spec o5 (alloc.vec.Vec.deref z) 0#usize
    (by have h0 : (0#usize).val = 0 := rfl; rw [h0, List.drop_zero, hdz]; rw [hnv] at l5; omega)
  step with h6 as ⟨o6, h6p⟩
  rw [h6p, h5p, hnv, hdz]
  simp [List.append_assoc]

/-- The bytes `encode_stats` appends: `Serialize.stats` of the bridged $\pi$ (`Spec.StateSerialize.stats_eq`). -/
def statsEnc (v vl : List JAM.ValidatorRecord) (c : List JAM.CoreRecord)
    (z : Std.ExtTreeMap Nat JAM.ServiceRecord) : List UInt8 :=
  JAM.Codec.varSeq JAM.Serialize.valRecord v ++ JAM.Codec.varSeq JAM.Serialize.valRecord vl ++
    JAM.Codec.seq JAM.Serialize.coreRecord c ++ serviceStatsEnc z

theorem encode_stats_spec (v vl : Slice jam_statistics.ValidatorRecord) (c : Slice jam_statistics.CoreRecord)
    (z : jam_collections.SortedMap Std.U32 jam_statistics.ServiceRecord) (hz : MapInv u32Nat z)
    (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (statsEnc (v.val.map vrec) (vl.val.map vrec) (c.val.map crec)
      (sortedMap u32Nat srec z)).length ≤ Usize.max) :
    encode_stats v vl c z out ⦃ out' => bytes out' = bytes out ++
      statsEnc (v.val.map vrec) (vl.val.map vrec) (c.val.map crec) (sortedMap u32Nat srec z) ⦄ := by
  unfold encode_stats
  simp only [statsEnc, List.length_append] at hlen ⊢
  step with encode_val_records_spec v out (by omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  step with encode_val_records_spec vl o1 (by omega) as ⟨o2, h2⟩
  have l2 := Refines.JamCodec.bytes_length_of h2
  step with encode_core_records_spec c o2 (by omega) as ⟨o3, h3⟩
  have l3 := Refines.JamCodec.bytes_length_of h3
  step with encode_service_stats_spec z hz o3 (by omega) as ⟨o4, h4⟩
  rw [h4, h3, h2, h1]
  simp [List.append_assoc]

/-! ## $C(3)$: $\beta$ with the belt -/

/-- `encode_mmr_loop`, with the exact length of what it appends as the capacity bound. -/
theorem mmr_loop_fit_spec (b : Slice (Option (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (i : Usize)
    (hlen : out.val.length + (((b.val.drop i.val).map (Option.map hashList)).map (JAM.Codec.opt id)).flatten.length
      ≤ Usize.max) :
    jam_history.encode_mmr_loop b out i ⦃ out' => bytes out' =
      bytes out ++ (((b.val.drop i.val).map (Option.map hashList)).map (JAM.Codec.opt id)).flatten ⦄ := by
  unfold jam_history.encode_mmr_loop
  dsimp only
  split
  · step as ⟨o, ho⟩
    have hd : b.val.drop i.val = o :: b.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by scalar_tac), ho]
    rw [hd] at hlen ⊢
    cases o with
    | none =>
      simp only [List.map_cons, Option.map_none, List.flatten_cons, Spec.History.opt_none,
        List.length_append, List.length_singleton] at hlen
      step as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      step with mmr_loop_fit_spec b out1 i2
        (by rw [hi2]; have := congrArg List.length hout1; simp at this; omega) as ⟨r, hr⟩
      rw [hr, hi2]
      simp [Spec.History.opt_none, bytes, hout1]
    | some h =>
      simp only [List.map_cons, Option.map_some, List.flatten_cons, Spec.History.opt_some,
        List.length_append, List.length_cons, hashList, ablob_toList, List.length_map]
        at hlen
      have hh : h.val.length = 32 := by simp
      step as ⟨out2, hout2⟩
      step with Refines.JamCodec.encode_hash_spec h out2 (by simp [hout2]; omega) as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      have hl : out1.val.length = out.val.length + 33 := by
        have := congrArg List.length hout1
        simp [bytes, hout2, Spec.Codec.blob_eq] at this; omega
      step with mmr_loop_fit_spec b out1 i2 (by rw [hl, hi2]; omega) as ⟨r, hr⟩
      rw [hr, hout1, hi2]
      simp [Spec.History.opt_some, bytes, hout2, Spec.Codec.blob_eq, hashList]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
termination_by b.val.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `encode_mmr` appends $\mathcal{E}_M$ of the bridged belt, given room for exactly that. -/
theorem encode_mmr_fit_spec (b : Slice (Option (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.MMR.encode (Bridge.History.mmr b.val)).length ≤ Usize.max) :
    jam_history.encode_mmr b out ⦃ out' => bytes out' = bytes out ++ JAM.MMR.encode (Bridge.History.mmr b.val) ⦄ := by
  unfold jam_history.encode_mmr
  rw [Spec.History.mmrEncode_eq, Bridge.History.mmr, List.length_map] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨n, hn⟩
  have hnv : n.val = b.val.length := by rw [hn]; simp
  step with Refines.JamCodec.encode_nat_spec_fit n out (by rw [hnv]; omega) as ⟨out1, hout1⟩
  have l1 := Refines.JamCodec.bytes_length_of hout1
  step with mmr_loop_fit_spec b out1 0#usize
    (by rw [show (0#usize).val = 0 from rfl, List.drop_zero]; rw [hnv] at l1; omega) as ⟨r, hr⟩
  rw [hr, hout1, hnv]
  simp [List.append_assoc]

/-- $C(3)$: the recent history and the belt. -/
theorem encode_recent_spec (h : Slice jam_codec.RecentBlock) (hP : ∀ x ∈ h.val, RecentOk x)
    (b : Slice (Option (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq recentEnc (h.val.map recentBlock) ++
      JAM.MMR.encode (Bridge.History.mmr b.val)).length ≤ Usize.max) :
    encode_recent h b out ⦃ out' => bytes out' = bytes out ++
      (JAM.Codec.varSeq recentEnc (h.val.map recentBlock) ++ JAM.MMR.encode (Bridge.History.mmr b.val)) ⦄ := by
  unfold encode_recent
  simp only [List.length_append] at hlen
  step with encode_recent_history_spec h hP out (by omega) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1
  step with encode_mmr_fit_spec b o1 (by omega) as ⟨o2, h2⟩
  rw [h2, h1, List.append_assoc]

/-! ## $T(\sigma)$ and $M_\sigma(\sigma)$ -/

open Bridge.Block in
/-- **Physical capacity** (undischarged): each of the sixteen component encodings $C(1)$–$C(16)$ of the
    bridged state (as `JAM.State.serializeList` lists them, `Spec.StateSerialize.serializeList_eq`) fits
    in a `usize`, and so does the number of dictionary entries,
    $16 + \sum_{\text{accounts}} (1 + |\text{entries}| + |\text{preimages}|)$. -/
structure SerialFits (s : jam_block.state.State) : Prop where
  /-- $C(1)$. -/
  c1 : (JAM.Codec.seq (JAM.Codec.varSeq id) (stateOf s).authPools).length ≤ Usize.max
  /-- $C(2)$. -/
  c2 : (JAM.Codec.seq (JAM.Codec.seq id) (stateOf s).authQueue).length ≤ Usize.max
  /-- $C(3)$. -/
  c3 : (JAM.Serialize.recent (stateOf s).recent).length ≤ Usize.max
  /-- $C(4)$. -/
  c4 : (JAM.Serialize.gamma (stateOf s)).length ≤ Usize.max
  /-- $C(5)$. -/
  c5 : (JAM.Serialize.disputes (stateOf s).disputes).length ≤ Usize.max
  /-- $C(6)$. -/
  c6 : (JAM.Codec.seq id (stateOf s).eta).length ≤ Usize.max
  /-- $C(7)$. -/
  c7 : (JAM.Serialize.keys (stateOf s).staging).length ≤ Usize.max
  /-- $C(8)$. -/
  c8 : (JAM.Serialize.keys (stateOf s).active).length ≤ Usize.max
  /-- $C(9)$. -/
  c9 : (JAM.Serialize.keys (stateOf s).prev).length ≤ Usize.max
  /-- $C(10)$. -/
  c10 : (JAM.Serialize.avail (stateOf s).avail).length ≤ Usize.max
  /-- $C(11)$. -/
  c11 : (JAM.Codec.fixed 4 (stateOf s).tau).length ≤ Usize.max
  /-- $C(12)$. -/
  c12 : (JAM.Serialize.privileges (stateOf s)).length ≤ Usize.max
  /-- $C(13)$. -/
  c13 : (JAM.Serialize.stats (stateOf s)).length ≤ Usize.max
  /-- $C(14)$. -/
  c14 : (JAM.Serialize.ready (stateOf s).ready).length ≤ Usize.max
  /-- $C(15)$. -/
  c15 : (JAM.Serialize.accumulated (stateOf s).accumulated).length ≤ Usize.max
  /-- $C(16)$. -/
  c16 : (JAM.Serialize.lastAccOut (stateOf s).lastAccOut).length ≤ Usize.max
  /-- The dictionary's entry count. -/
  dict : 16 + (s.accounts.val.map fun e => acctLoad e.value).sum ≤ Usize.max

theorem ofList_insAll (l : List (List UInt8 × List UInt8)) : Std.ExtTreeMap.ofList l compare = insAll ∅ l := by
  rw [Std.ExtTreeMap.ofList_eq_insertMany_empty, Std.ExtTreeMap.insertMany_list_eq_foldl]; rfl

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

@[simp] theorem new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl

theorem bytes_new : bytes (alloc.vec.Vec.new U8) = [] := rfl
theorem new_len : (alloc.vec.Vec.new U8).val.length = 0 := rfl

section
open Bridge.Block
variable (s : jam_block.state.State)

theorem c1_eq : JAM.Codec.seq (JAM.Codec.varSeq id) (stateOf s).authPools =
    JAM.Codec.seq (JAM.Codec.varSeq id) ((alloc.vec.Vec.deref s.auth_pools).val.map (·.val.map hashList)) := by
  simp [stateOf, pools, hashes, deref_val]
theorem c2_eq : JAM.Codec.seq (JAM.Codec.seq id) (stateOf s).authQueue =
    JAM.Codec.seq (JAM.Codec.seq id) ((alloc.vec.Vec.deref s.auth_queue).val.map (·.val.map hashList)) := by
  simp [stateOf, pools, hashes, deref_val]
theorem c3_eq : JAM.Serialize.recent (stateOf s).recent =
    JAM.Codec.varSeq recentEnc ((alloc.vec.Vec.deref s.recent_history).val.map recentBlock) ++
      JAM.MMR.encode (Bridge.History.mmr (alloc.vec.Vec.deref s.belt).val) := by
  rw [recent_eq]; simp only [stateOf, deref_val]; rfl
theorem c4_eq : JAM.Serialize.gamma (stateOf s) =
    gammaEnc (alloc.vec.Vec.deref s.pending).val (alloc.vec.Vec.deref s.ring_root) s.seal_keys
      (alloc.vec.Vec.deref s.accumulator).val := by
  rw [gamma_eq]; simp [stateOf, gammaEnc, deref_val, bytes, sbytes]
theorem c5_eq : JAM.Serialize.disputes (stateOf s).disputes = JAM.Serialize.disputes
    ⟨sortedSet octets32 s.disputes.good, sortedSet octets32 s.disputes.bad,
      sortedSet octets32 s.disputes.wonky, sortedSet octets32 s.disputes.offenders⟩ := rfl
theorem c6_eq (e : Slice (Std.Array U8 32#usize)) (he : e.val = s.eta.val) :
    JAM.Codec.seq id (stateOf s).eta = JAM.Codec.seq hashList e.val := by
  rw [he]; exact seq_alist_hash _
theorem c7_eq : JAM.Serialize.keys (stateOf s).staging =
    JAM.Serialize.keys ((alloc.vec.Vec.deref s.staging).val.map key336) := by
  simp [stateOf, deref_val, keys_alist]
theorem c8_eq : JAM.Serialize.keys (stateOf s).active =
    JAM.Serialize.keys ((alloc.vec.Vec.deref s.active).val.map key336) := by
  simp [stateOf, deref_val, keys_alist]
theorem c9_eq : JAM.Serialize.keys (stateOf s).prev =
    JAM.Serialize.keys ((alloc.vec.Vec.deref s.prev).val.map key336) := by
  simp [stateOf, deref_val, keys_alist]
theorem c10_eq : JAM.Serialize.avail (stateOf s).avail =
    JAM.Serialize.avail (availAssignments (alloc.vec.Vec.deref s.avail).val) := by
  simp [stateOf, deref_val]
theorem c12_eq : JAM.Serialize.privileges (stateOf s) =
    privilegesEnc s.manager.val ((alloc.vec.Vec.deref s.assigners).val.map (·.val)) s.delegator.val
      s.registrar.val (sortedMap u32Nat (fun g : Std.U64 => g.val) s.always_acc) := by
  rw [privileges_eq]; simp [stateOf, privilegesEnc, deref_val]
theorem c13_eq : JAM.Serialize.stats (stateOf s) =
    statsEnc ((alloc.vec.Vec.deref s.val_stats).val.map vrec) ((alloc.vec.Vec.deref s.val_stats_last).val.map vrec)
      ((alloc.vec.Vec.deref s.core_stats).val.map crec) (sortedMap u32Nat srec s.service_stats) := by
  rw [stats_eq]; simp [stateOf, statsEnc, serviceStatsEnc, deref_val]
theorem c14_eq : JAM.Serialize.ready (stateOf s).ready =
    JAM.Serialize.ready ((alloc.vec.Vec.deref s.ready).val.map fun q => q.val.map Bridge.Acc.readyEntryOf) := by
  simp [stateOf, deref_val]
theorem c15_eq : JAM.Serialize.accumulated (stateOf s).accumulated =
    JAM.Serialize.accumulated ((alloc.vec.Vec.deref s.accumulated).val.map Bridge.hashSet) := by
  simp [stateOf, deref_val]
theorem c16_eq : JAM.Serialize.lastAccOut (stateOf s).lastAccOut =
    JAM.Serialize.lastAccOut ((alloc.vec.Vec.deref s.last_acc_out).val.map fun p => (p.1.val, hashList p.2)) := by
  simp only [stateOf, deref_val]
  congr 1; apply List.map_congr_left; intro p _; simp [Bridge.Acc.outputOf, Bridge.Acc.octetsOf, hashList]

end

open Bridge.Block in
/-- **$T(\sigma)$.** For a `jam_shuffle::Hasher` refining Blake2b-256 (the account keys' hash), a state
    carrying its representation invariants and fitting in memory, `serialize_state` returns (without
    panicking) a dictionary with ascending keys that reads as jam-lean's `JAM.State.serialize` of the
    bridged state. -/
theorem serialize_state_spec {T : Type} (ish : jam_shuffle.Hasher T) (hH : HashRefines ish.hash256)
    (s : jam_block.state.State) (hs : StateInvR s) (hf : SerialFits s) :
    serialize_state ish s ⦃ d => MapInv key31 d ∧ sortedMap key31 bytes d = (stateOf s).serialize ⦄ := by
  have f1 := hf.c1
  have f2 := hf.c2
  have f3 := hf.c3
  have f4 := hf.c4
  have f5 := hf.c5
  have f6 := hf.c6
  have f7 := hf.c7
  have f8 := hf.c8
  have f9 := hf.c9
  have f10 := hf.c10
  have f11 := hf.c11
  have f12 := hf.c12
  have f13 := hf.c13
  have f14 := hf.c14
  have f15 := hf.c15
  have f16 := hf.c16
  have hdict := hf.dict
  unfold serialize_state
  step with Refines.JamCollections.sortedMap_empty_spec _ key31 bytes as ⟨d0, e0, i0⟩
  have l0 : d0.val.length = 0 := by rw [dict_len d0 i0, e0]; rfl
  -- C(1)
  step with auth_pools_spec _ _ (by rw [new_len, Nat.zero_add, ← c1_eq]; exact f1) as ⟨c1, hc1⟩
  step as ⟨k1, hk1⟩
  step with dict_insert_spec d0 k1 c1 i0 (by omega) as ⟨d1, e1, i1, l1⟩
  -- C(2)
  step with encode_auth_queue_spec _ _ (by rw [new_len, Nat.zero_add, ← c2_eq]; exact f2) as ⟨c2, hc2⟩
  step as ⟨k2, hk2⟩
  step with dict_insert_spec d1 k2 c2 i1 (by omega) as ⟨d2, e2, i2, l2⟩
  -- C(3)
  step with encode_recent_spec _ (by rw [deref_val]; exact hs.recent) _ _
    (by rw [new_len, Nat.zero_add, ← c3_eq]; exact f3) as ⟨c3, hc3⟩
  step as ⟨k3, hk3⟩
  step with dict_insert_spec d2 k3 c3 i2 (by omega) as ⟨d3, e3, i3, l3⟩
  -- C(4)
  step with encode_gamma_spec _ _ _ _ _ (by rw [new_len, Nat.zero_add, ← c4_eq]; exact f4) as ⟨c4, hc4⟩
  step as ⟨k4, hk4⟩
  step with dict_insert_spec d3 k4 c4 i3 (by omega) as ⟨d4, e4, i4, l4⟩
  -- C(5)
  step with encode_disputes_spec _ _ _ _ hs.disputes.1 hs.disputes.2.1 hs.disputes.2.2.1 hs.disputes.2.2.2 _
    (by rw [new_len, Nat.zero_add, ← c5_eq]; exact f5) as ⟨c5, hc5⟩
  step as ⟨k5, hk5⟩
  step with dict_insert_spec d4 k5 c5 i4 (by omega) as ⟨d5, e5, i5, l5⟩
  -- C(6)
  step as ⟨e, he⟩
  have hev : e.val = s.eta.val := by rw [he]; simp [Std.Array.to_slice]
  step with put_seq_spec _ _ _ hash_comp e _ (fun _ _ => trivial)
    (by rw [new_len, Nat.zero_add, ← c6_eq s e hev]; exact f6) as ⟨c6, hc6⟩
  step as ⟨k6, hk6⟩
  step with dict_insert_spec d5 k6 c6 i5 (by omega) as ⟨d6, e6, i6, l6⟩
  -- C(7)–C(9)
  step with keys_spec _ _ (by rw [new_len, Nat.zero_add, ← c7_eq]; exact f7) as ⟨c7, hc7⟩
  step as ⟨k7, hk7⟩
  step with dict_insert_spec d6 k7 c7 i6 (by omega) as ⟨d7, e7, i7, l7⟩
  step with keys_spec _ _ (by rw [new_len, Nat.zero_add, ← c8_eq]; exact f8) as ⟨c8, hc8⟩
  step as ⟨k8, hk8⟩
  step with dict_insert_spec d7 k8 c8 i7 (by omega) as ⟨d8, e8, i8, l8⟩
  step with keys_spec _ _ (by rw [new_len, Nat.zero_add, ← c9_eq]; exact f9) as ⟨c9, hc9⟩
  step as ⟨k9, hk9⟩
  step with dict_insert_spec d8 k9 c9 i8 (by omega) as ⟨d9, e9, i9, l9⟩
  -- C(10)
  step with avail_spec _ (by rw [deref_val]; exact fun o ho a hoa => (hs.rho o ho a hoa).1) _
    (by rw [new_len, Nat.zero_add, ← c10_eq]; exact f10) as ⟨c10, hc10⟩
  step as ⟨k10, hk10⟩
  step with dict_insert_spec d9 k10 c10 i9 (by omega) as ⟨d10, e10, i10, l10⟩
  -- C(11)
  step as ⟨t, ht⟩
  have htv : t.val = s.tau.val := by rw [ht]; exact Refines.JamCodec.cast_u64_val _ (by decide)
  step with Refines.JamCodec.encode_fixed_spec 4#usize t _
    (by rw [new_len, Nat.zero_add]; rw [Spec.Codec.length_fixed] at f11; simpa using f11) as ⟨c11, hc11⟩
  step as ⟨k11, hk11⟩
  step with dict_insert_spec d10 k11 c11 i10 (by omega) as ⟨d11, e11, i11, l11⟩
  -- C(12)
  step with encode_privileges_spec _ _ _ _ _ hs.alwaysAcc _
    (by rw [new_len, Nat.zero_add, ← c12_eq]; exact f12) as ⟨c12, hc12⟩
  step as ⟨k12, hk12⟩
  step with dict_insert_spec d11 k12 c12 i11 (by omega) as ⟨d12, e12, i12, l12⟩
  -- C(13)
  step with encode_stats_spec _ _ _ _ hs.serviceStats _
    (by rw [new_len, Nat.zero_add, ← c13_eq]; exact f13) as ⟨c13, hc13⟩
  step as ⟨k13, hk13⟩
  step with dict_insert_spec d12 k13 c13 i12 (by omega) as ⟨d13, e13, i13, l13⟩
  -- C(14)
  step with encode_ready_spec _ (by rw [deref_val]; exact hs.ready) _
    (by rw [new_len, Nat.zero_add, ← c14_eq]; exact f14) as ⟨c14, hc14⟩
  step as ⟨k14, hk14⟩
  step with dict_insert_spec d13 k14 c14 i13 (by omega) as ⟨d14, e14, i14, l14⟩
  -- C(15)
  step with encode_accumulated_spec _ (by rw [deref_val]; exact hs.accumulated) _
    (by rw [new_len, Nat.zero_add, ← c15_eq]; exact f15) as ⟨c15, hc15⟩
  step as ⟨k15, hk15⟩
  step with dict_insert_spec d14 k15 c15 i14 (by omega) as ⟨d15, e15, i15, l15⟩
  -- C(16)
  step with last_acc_out_spec _ _ (by rw [new_len, Nat.zero_add, ← c16_eq]; exact f16) as ⟨c16, hc16⟩
  step as ⟨k16, hk16⟩
  step with dict_insert_spec d15 k16 c16 i15 (by omega) as ⟨d16, e16, i16, l16⟩
  -- δ
  step with put_accounts_spec ish hH d16 s.accounts i16 hs.accounts (by omega) as ⟨d, hdi, hde, _⟩
  refine ⟨hdi, ?_⟩
  rw [hde, serialize_eq, serializeList_eq, ofList_insAll, insAll_append]
  have hacc : (stateOf s).accounts = accountsOf s.accounts := rfl
  rw [hacc]
  refine congrArg (fun m => insAll m _) ?_
  rw [e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
    hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14, hk15, hk16]
  simp only [bytes_new, List.nil_append, insAll_cons, insAll_nil]
  have htau : (stateOf s).tau = t.val := by rw [htv]; rfl
  rw [c1_eq, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq s e hev, c7_eq, c8_eq, c9_eq, c10_eq, htau, c12_eq, c13_eq,
    c14_eq, c15_eq, c16_eq]

open Bridge.Block in
/-- The lengths of the sixteen component encodings $C(1)$–$C(16)$ of a jam-lean state. -/
def components (σ : JAM.State) : List Nat :=
  [(JAM.Codec.seq (JAM.Codec.varSeq id) σ.authPools).length, (JAM.Codec.seq (JAM.Codec.seq id) σ.authQueue).length,
   (JAM.Serialize.recent σ.recent).length, (JAM.Serialize.gamma σ).length, (JAM.Serialize.disputes σ.disputes).length,
   (JAM.Codec.seq id σ.eta).length, (JAM.Serialize.keys σ.staging).length, (JAM.Serialize.keys σ.active).length,
   (JAM.Serialize.keys σ.prev).length, (JAM.Serialize.avail σ.avail).length, (JAM.Codec.fixed 4 σ.tau).length,
   (JAM.Serialize.privileges σ).length, (JAM.Serialize.stats σ).length, (JAM.Serialize.ready σ.ready).length,
   (JAM.Serialize.accumulated σ.accumulated).length, (JAM.Serialize.lastAccOut σ.lastAccOut).length]

open Bridge.Block in
/-- **$M_\sigma(\sigma)$.** For a `jam_shuffle::Hasher` and a `jam_hash::Blake2b256` instance that both
    refine Blake2b-256, a state carrying its representation invariants and fitting in memory,
    `state_root` returns (without panicking) jam-lean's `JAM.State.root` of the bridged state. -/
theorem state_root_spec {T : Type} (ish : jam_shuffle.Hasher T) (ib : jam_hash.Blake2b256 T)
    (hH : HashRefines ish.hash256) (hB : HashRefines ib.hash256)
    (s : jam_block.state.State) (hs : StateInvR s) (hf : SerialFits s) :
    state_root ish ib s ⦃ r => octets r.val = (stateOf s).root ⦄ := by
  unfold state_root
  step with serialize_state_spec ish hH s hs hf as ⟨d, hdi, hde⟩
  step with dict_root_spec ib hB d hdi as ⟨r, hr⟩
  rw [hr, hde, root_eq]

/-! ## The hypotheses are satisfiable -/

/-- The proved Blake2b-256 (`jam_hash::Blake2b`) as the account-key hasher too, as the Rust
    tests' `B2` instance does. -/
def blake2bShuffle : jam_shuffle.Hasher jam_hash.blake2b.Blake2b :=
  ⟨jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256.hash256⟩

open Bridge.Block in
/-- `state_root` with the proved Blake2b-256 for both hashes: no hash hypothesis. -/
theorem state_root_blake2b (s : jam_block.state.State) (hs : StateInvR s) (hf : SerialFits s) :
    state_root blake2bShuffle jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 s ⦃ r =>
      octets r.val = (stateOf s).root ⦄ :=
  state_root_spec _ _ Refines.JamHash.Blake2b.blake2b_hashRefines Refines.JamHash.Blake2b.blake2b_hashRefines
    s hs hf

open Bridge.Block in
/-- `state_root` with jam-lean's own Blake2b-256 (`Bridge.model`) for both hashes. -/
theorem state_root_model (s : jam_block.state.State) (hs : StateInvR s) (hf : SerialFits s) :
    state_root (⟨Bridge.model⟩ : jam_shuffle.Hasher Unit) (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit) s ⦃ r =>
      octets r.val = (stateOf s).root ⦄ :=
  state_root_spec _ _ Bridge.hashRefines_model Bridge.hashRefines_model s hs hf

theorem usize_max_ge' : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

open Bridge.Block in
/-- A sufficient condition for `SerialFits` on every target: the sixteen component encodings and the
    dictionary's entry count together below $2^{32}$. (On 64-bit targets far larger states fit, but
    Aeneas keeps `usize`'s width abstract, so only $2^{32} - 1 \le$ `Usize.max` is known.) -/
theorem serialFits_of_lt (s : jam_block.state.State)
    (h : (components (stateOf s)).sum + 16 + (s.accounts.val.map fun e => acctLoad e.value).sum < 2 ^ 32) :
    SerialFits s := by
  have hu := usize_max_ge'
  simp only [components, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The all-zero hash. -/
def zeroHash32 : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

/-- The empty state: every sequence, set and dictionary empty, $\eta$ four zero hashes,
    $\gamma_S$ an empty key sequence, every scalar $0$. -/
def emptyState : jam_block.state.State where
  auth_pools := alloc.vec.Vec.new _
  auth_queue := alloc.vec.Vec.new _
  recent_history := alloc.vec.Vec.new _
  belt := alloc.vec.Vec.new _
  last_acc_out := alloc.vec.Vec.new _
  pending := alloc.vec.Vec.new _
  ring_root := alloc.vec.Vec.new _
  seal_keys := .Keys (alloc.vec.Vec.new _)
  accumulator := alloc.vec.Vec.new _
  accounts := alloc.vec.Vec.new _
  eta := Std.Array.repeat 4#usize zeroHash32
  staging := alloc.vec.Vec.new _
  active := alloc.vec.Vec.new _
  prev := alloc.vec.Vec.new _
  avail := alloc.vec.Vec.new _
  tau := 0#u32
  manager := 0#u32
  assigners := alloc.vec.Vec.new _
  delegator := 0#u32
  registrar := 0#u32
  always_acc := alloc.vec.Vec.new _
  disputes := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
  val_stats := alloc.vec.Vec.new _
  val_stats_last := alloc.vec.Vec.new _
  core_stats := alloc.vec.Vec.new _
  service_stats := alloc.vec.Vec.new _
  ready := alloc.vec.Vec.new _
  accumulated := alloc.vec.Vec.new _

open Bridge.Block in
theorem emptyState_inv : StateInvR emptyState := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [emptyState, MapInv, SetInv, Spec.Collections.Asc, RhoInv, new_val]

theorem set_toList_empty : (∅ : Std.ExtTreeSet (List UInt8) compare).toList = [] :=
  Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl

theorem map_toList_empty {V : Type} : (∅ : Std.ExtTreeMap Nat V compare).toList = [] :=
  Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl

theorem hashList_zero32 : (hashList zeroHash32).length = 32 := by
  simp [hashList, zeroHash32, Std.Array.repeat]

open Bridge.Block in
theorem emptyState_fits : SerialFits emptyState := by
  apply serialFits_of_lt
  have n0 := Spec.Codec.length_nat_le 0
  have hacc : (emptyState.accounts.val.map fun e => acctLoad e.value).sum = 0 := rfl
  rw [hacc]
  simp only [components]
  rw [c1_eq, c2_eq, c3_eq, c4_eq, c5_eq, c6_eq emptyState (Std.Array.to_slice emptyState.eta) rfl, c7_eq, c8_eq,
    c9_eq, c10_eq, c12_eq, c13_eq, c14_eq, c15_eq, c16_eq]
  simp [deref_val, emptyState, gammaEnc, statsEnc,
    serviceStatsEnc, privilegesEnc, sealEnc, Bridge.JamSafrole.sealKeys, keys_eq, Spec.Codec.varSeq_eq,
    Spec.Codec.seq_nil, Spec.History.mmrEncode_eq, disputes_eq, hashSet_eq, avail_eq, ready_eq,
    accumulated_eq, lastAccOut_eq, Bridge.History.mmr, Spec.Codec.length_fixed, stateOf, sortedSet, sortedMap,
    availAssignments, Spec.Codec.seq_cons, hashList_zero32, set_toList_empty,
    map_toList_empty]
  have n1 := Spec.Codec.length_nat_le 1
  omega

open Bridge.Block in
/-- Every hypothesis of `state_root_spec` holds together: the empty state, with the proved Blake2b-256. -/
theorem state_root_empty :
    state_root blake2bShuffle jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 emptyState ⦃ r =>
      octets r.val = (stateOf emptyState).root ⦄ :=
  state_root_blake2b emptyState emptyState_inv emptyState_fits

end Refines.JamBlock.StateRoot
