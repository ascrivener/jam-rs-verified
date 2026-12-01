import Generated.JamAssurances.Funs
import Bridge.JamAssurances
import Bridge.EdVerify
import Bridge.Hash
import Refines.JamCodec
import Spec.Assurances

/-! # Assurances (`crates/jam-assurances`): helpers, the signed message, one assurance's checks -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAssurances

open jam_assurances Bridge Refines.JamCodec

@[step] theorem bit_at_spec (bs : Slice Bool) (i : Usize) :
    bit_at bs i ⦃ b => b = bs.val.getD i.val false ⦄ := by
  unfold bit_at
  dsimp only
  split
  · rename_i h
    step as ⟨b, hb⟩
    rw [hb, List.getD_eq_getElem _ _ (by scalar_tac)]
  · rename_i h
    simp only [WP.spec_ok]
    rw [List.getD_eq_default _ _ (by scalar_tac)]

theorem X_AVAILABLE_bytes :
    (X_AVAILABLE.val.map fun b => UInt8.ofNat b.val) = JAM.Xavailable := by
  rw [Spec.Assurances.Xavailable_eq]; unfold X_AVAILABLE; simp [Std.Array.make]

/-- $\mathsf{X}_A \frown \mathcal{H}(\mathcal{E}(\mathbf{H}_P, f))$, for a Blake2b instance satisfying
    `HashRefines`. -/
@[step] theorem assurance_message_spec {Hs : Type} (hinst : jam_hash.Blake2b256 Hs)
    (hH : HashRefines hinst.hash256) (parent : Std.Array U8 32#usize) (bits : Slice Bool)
    (hb : 32 + (JAM.Codec.bits bits.val).length ≤ Usize.max) :
    assurance_message hinst parent bits ⦃ m =>
      bytes m = JAM.assuranceMessage (ablob parent) bits.val ∧ m.val.length = 45 ⦄ := by
  unfold assurance_message
  step with encode_hash_spec parent (alloc.vec.Vec.new U8) (by simp; scalar_tac) as ⟨e, he⟩
  have le := bytes_length_of he; simp [blob_ablob_length] at le
  step with encode_bits_spec bits e (by rw [le]; omega) as ⟨e1, he1⟩
  obtain ⟨h, hh, hhv⟩ := hH (alloc.vec.Vec.deref e1)
  simp only [hh]
  step as ⟨s1, hs1⟩
  step as ⟨m, hm⟩
  step with encode_hash_spec h m (by rw [hm, hs1]; simp; scalar_tac) as ⟨m1, hm1⟩
  constructor
  · rw [hm1, Spec.Assurances.assuranceMessage_eq]
    have hm' : bytes m = JAM.Xavailable := by
      rw [bytes_def, hm, hs1]; simp [Array.to_slice, X_AVAILABLE_bytes]
    rw [hm']
    congr 1
    have hd : byteArr (alloc.vec.Vec.deref e1).val = ⟨(JAM.Codec.blob (ablob parent) ++
        JAM.Codec.bits bits.val).toArray⟩ := by
      have : (alloc.vec.Vec.deref e1).val = e1.val := by simp [alloc.vec.Vec.deref]
      rw [this, byteArr]; congr 1; rw [← bytes_def, he1, he]; simp [bytes_def]
    rw [← hd, ← hhv, Spec.Codec.blob_eq]
    simp [byteArr, ablob]
  · have := bytes_length_of hm1
    simp [bytes_def, blob_ablob_length] at this
    rw [this, hm, hs1]; simp [Array.to_slice]

theorem getD_availAssignments_isNone (ρ : List (Option jam_codec.AvailAssignment)) (c : Nat) :
    ((availAssignments ρ).getD c none).isNone = (ρ.getD c none).isNone := by
  unfold availAssignments
  by_cases h : c < ρ.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; rfl

theorem bits_on_empty_core_loop_spec (rho : Slice (Option jam_codec.AvailAssignment))
    (bits : Slice Bool) (c : Usize) (hc : c.val ≤ rho.length) :
    bits_on_empty_core_loop rho bits c ⦃ b => b = (List.range' c.val (rho.length - c.val)).any
      (fun c => bits.val.getD c false && ((availAssignments rho.val).getD c none).isNone) ⦄ := by
  unfold bits_on_empty_core_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨b, hb⟩
    step as ⟨o, ho⟩
    have hk : rho.length - c.val = (rho.length - (c.val + 1)) + 1 := by scalar_tac
    have hiso : (core.option.Option.is_none o) = ((availAssignments rho.val).getD c.val none).isNone := by
      rw [getD_availAssignments_isNone, List.getD_eq_getElem _ _ (by scalar_tac), ho]
      cases rho.val[c.val] <;> rfl
    rw [hk, List.range'_succ, List.any_cons, ← hiso, ← hb]
    by_cases h1 : b = true
    · rcases o with _ | p
      · simp [h1, core.option.Option.is_none]
      · simp only [h1, core.option.Option.is_none, Option.isNone_some, ↓reduceIte, Bool.true_and,
          Bool.false_or, Bool.false_eq_true]
        step as ⟨c1, hc1⟩
        step with bits_on_empty_core_loop_spec rho bits c1 (by scalar_tac) as ⟨r, hr⟩
        rw [hr, hc1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
      step as ⟨c1, hc1⟩
      step with bits_on_empty_core_loop_spec rho bits c1 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hc1]
  · rename_i hge
    have : rho.length - c.val = 0 := by scalar_tac
    simp [this]
termination_by rho.length - c.val
decreasing_by all_goals scalar_decr_tac

/-- A Rust unit result as jam-lean's. -/
def unitResult : core.result.Result Unit AssurancesError → Except JAM.AssurancesError Unit
  | .Ok _ => .ok ()
  | .Err e => .error (assurancesError e)

theorem bits_fit (bits : Slice Bool) : 32 + (JAM.Codec.bits bits.val).length ≤ Usize.max := by
  rw [Spec.Codec.bits_eq]; simp only [List.length_map, List.length_range]
  have := bits.property
  scalar_tac

/-- **One assurance's conditions** (jam-lean `checkAssurance`), in jam-lean's order. -/
@[step] theorem check_assurance_spec {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs)
    (einst : jam_ed25519.EdVerify E) (hH : HashRefines hinst.hash256) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (i : AssurancesInput)
    (rho : Slice (Option jam_codec.AvailAssignment)) (prev : Option U16) (a : jam_codec.Assurance) :
    check_assurance hinst einst i rho prev a ⦃ r => unitResult r =
      JAM.checkAssurance c (assurancesInput i) (availAssignments rho.val) (prev.map (·.val))
        (assurance a) ⦄ := by
  rw [Spec.Assurances.checkAssurance_eq]
  unfold check_assurance
  have hlenA : (assurancesInput i).activeEd.length = i.active_ed.val.length := by
    simp [assurancesInput]
  -- the shared tail: signature, then bits
  have tail : a.assurer.val < i.active_ed.val.length → (do
      let s := alloc.vec.Vec.deref a.bitfield
      let m ← assurance_message hinst i.parent s
      let i3 ← lift (UScalar.cast .Usize a.assurer)
      let a1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Array U8 32#usize))
        i.active_ed i3
      let s1 ← lift (Std.Array.to_slice a1)
      let s2 := alloc.vec.Vec.deref m
      let s3 ← lift (Std.Array.to_slice a.signature)
      let b ← einst.ed_verify s1 s2 s3
      if b then do
        let s4 := alloc.vec.Vec.deref a.bitfield
        let b1 ← bits_on_empty_core rho s4
        if b1 then ok (core.result.Result.Err AssurancesError.CoreNotEngaged)
        else ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err AssurancesError.BadSignature)) ⦃ r =>
      unitResult r =
        if ¬ c.edVerify ((assurancesInput i).activeEd.getD (assurance a).assurer [])
            (JAM.assuranceMessage (assurancesInput i).parent (assurance a).bitfield)
            (assurance a).signature.toList then .error .badSignature
        else if (List.range (availAssignments rho.val).length).any (fun c =>
            (assurance a).bitfield.getD c false && ((availAssignments rho.val).getD c none).isNone) then
          .error .coreNotEngaged
        else .ok () ⦄ := by
    intro hlt
    have hd : (alloc.vec.Vec.deref a.bitfield).val = a.bitfield.val := by simp [alloc.vec.Vec.deref]
    step with assurance_message_spec hinst hH i.parent (alloc.vec.Vec.deref a.bitfield)
      (bits_fit _) as ⟨m, hm, hml⟩
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = a.assurer.val := by rw [hi3]; simp
    step as ⟨a1, ha1⟩
    step as ⟨s1, hs1⟩
    step as ⟨s3, hs3⟩
    have hm64 : (alloc.vec.Vec.deref m).length + 64 ≤ Usize.max := by
      simp [alloc.vec.Vec.deref, hml]; scalar_tac
    step with hE s1 (alloc.vec.Vec.deref m) s3 hm64 as ⟨b, hb⟩
    have hk : sbytes s1 = (assurancesInput i).activeEd.getD (assurance a).assurer [] := by
      simp only [assurancesInput, assurance]
      rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
      simp [hs1, ha1, hi3v, hashList, ablob, Array.to_slice]
    have hmsg : sbytes (alloc.vec.Vec.deref m) =
        JAM.assuranceMessage (assurancesInput i).parent (assurance a).bitfield := by
      have : sbytes (alloc.vec.Vec.deref m) = bytes m := by simp [alloc.vec.Vec.deref]
      rw [this, hm, hd]; rfl
    have hsg : sbytes s3 = (assurance a).signature.toList := by
      simp [hs3, assurance, ablob, Array.to_slice]
    rw [hk, hmsg, hsg] at hb
    by_cases hv : c.edVerify ((assurancesInput i).activeEd.getD (assurance a).assurer [])
        (JAM.assuranceMessage (assurancesInput i).parent (assurance a).bitfield)
        (assurance a).signature.toList = true
    · rw [hb, hv]
      simp only [↓reduceIte, not_true_eq_false]
      step with bits_on_empty_core_loop_spec rho (alloc.vec.Vec.deref a.bitfield) 0#usize (by simp)
        as ⟨b1, hb1⟩
      have hr : (List.range' 0 (rho.length - 0)) = List.range (availAssignments rho.val).length := by
        simp [availAssignments, List.range_eq_range']
      rw [hr, hd] at hb1
      have hb1' : b1 = (List.range (availAssignments rho.val).length).any (fun c =>
          (assurance a).bitfield.getD c false && ((availAssignments rho.val).getD c none).isNone) := hb1
      rw [hb1']
      generalize (List.range (availAssignments rho.val).length).any _ = X
      cases X <;> simp [unitResult, assurancesError]
    · have hv' : c.edVerify ((assurancesInput i).activeEd.getD (assurance a).assurer [])
          (JAM.assuranceMessage (assurancesInput i).parent (assurance a).bitfield)
          (assurance a).signature.toList = false := by simpa using hv
      rw [hb, hv']
      simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true, WP.spec_ok]
      rfl
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = a.assurer.val := by rw [hi1]; simp
  split
  · rename_i hge
    have : ¬ (assurance a).assurer < (assurancesInput i).activeEd.length := by
      rw [hlenA]; simp [assurance]; scalar_tac
    simp only [WP.spec_ok, this, not_false_eq_true, ↓reduceIte]; rfl
  · rename_i hlt
    have hlt' : a.assurer.val < i.active_ed.val.length := by scalar_tac
    have : (assurance a).assurer < (assurancesInput i).activeEd.length := by
      rw [hlenA]; simpa [assurance] using hlt'
    simp only [this, not_true_eq_false, ↓reduceIte]
    cases prev with
    | none =>
      simp only [Option.map_none, Bool.false_eq_true, ↓reduceIte]
      exact tail hlt'
    | some p =>
      simp only [Option.map_some]
      split
      · rename_i hp
        have : decide ¬p.val < (assurance a).assurer = true := by simp [assurance]; scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok]; rfl
      · rename_i hp
        have : decide ¬p.val < (assurance a).assurer = false := by simp [assurance]; scalar_tac
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact tail hlt'

end Refines.JamAssurances
