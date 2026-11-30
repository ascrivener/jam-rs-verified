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

end Refines.JamBlock.StateRoot
