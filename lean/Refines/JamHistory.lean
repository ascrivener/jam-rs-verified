import Generated.JamHistory.Funs
import Spec.JamHistory
import Bridge.JamHistory
import Refines.JamCollections
import Refines.JamCodec
import Refines.JamHash.Keccak

/-! # The Rust recent history refines jam-lean's (GP v0.8.1 §7, Appendix E)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamHistory.lean`. The
Keccak parameter is any `Keccak256` instance satisfying `Bridge.KeccakRefines`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamHistory

open jam_history Bridge Bridge.History

theorem hashList_eq_byteArr (b : Std.Array U8 32#usize) : hashList b = (byteArr b.val).toList := by
  simp [hashList, byteArr]

theorem keccak_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256) (m : Slice U8) :
    inst.keccak256 m ⦃ b => hashList b = (JAM.Keccak.keccak256 (byteArr m.val)).toList ⦄ := by
  obtain ⟨b, hb, hbv⟩ := hK m
  simp [hb, hashList_eq_byteArr, hbv]

/-- Copying the 32 octets of a hash, from index `i` (first loop of `concat2`). -/
theorem copy32_spec (a : Std.Array U8 32#usize) (m : alloc.vec.Vec U8) (i : Usize)
    (hm : m.length + (32 - i.val) ≤ Usize.max) :
    concat2_loop0 a m i ⦃ m' => m'.val = m.val ++ a.val.drop i.val ⦄ := by
  unfold concat2_loop0
  split
  · step*
    · simp [m1_post]; scalar_tac
    · rw [m'_post, m1_post, i2_post, i1_post, List.append_assoc,
        List.drop_eq_getElem_cons (show i.val < a.val.length by simp; scalar_tac)]
      rfl
  · have : 32 ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ i.val by simp; omega)]
termination_by 32 - i.val
decreasing_by all_goals scalar_tac

/-- The second loop of `concat2`. -/
theorem copy32b_spec (a : Std.Array U8 32#usize) (m : alloc.vec.Vec U8) (j : Usize)
    (hm : m.length + (32 - j.val) ≤ Usize.max) :
    concat2_loop1 a m j ⦃ m' => m'.val = m.val ++ a.val.drop j.val ⦄ := by
  unfold concat2_loop1
  split
  · step*
    · simp [m1_post]; scalar_tac
    · rw [m'_post, m1_post, j1_post, i_post, List.append_assoc,
        List.drop_eq_getElem_cons (show j.val < a.val.length by simp; scalar_tac)]
      rfl
  · have : 32 ≤ j.val := by scalar_tac
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ j.val by simp; omega)]
termination_by 32 - j.val
decreasing_by all_goals scalar_tac

/-- `a ⌢ b`. -/
theorem concat2_spec (a b : Std.Array U8 32#usize) : concat2 a b ⦃ m => m.val = a.val ++ b.val ⦄ := by
  unfold concat2
  step with copy32_spec a (alloc.vec.Vec.new U8) 0#usize (by simp; scalar_tac) as ⟨m, hm⟩
  step with copy32b_spec b m 0#usize (by simp [hm]; scalar_tac) as ⟨m', hm'⟩
  simp [hm', hm]

theorem byteArr_append (a b : List U8) : byteArr (a ++ b) = byteArr a ++ byteArr b := by
  apply ByteArray.ext; simp [byteArr, ByteArray.data_append]

theorem byteArr_hash (a b : Std.Array U8 32#usize) :
    (⟨(hashList a ++ hashList b).toArray⟩ : ByteArray) = byteArr (a.val ++ b.val) := by
  apply ByteArray.ext; simp [byteArr, hashList]

theorem mmr_append_loop_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (r : alloc.vec.Vec (Option (Std.Array U8 32#usize))) (carry : Std.Array U8 32#usize) (n : Usize)
    (hr : r.length < Usize.max) :
    mmr_append_loop inst r carry n ⦃ r' =>
      mmr r'.val = JAM.MMR.place JAM.Keccak.keccak256 (mmr r.val) (hashList carry) n.val ⦄ := by
  unfold mmr_append_loop
  simp only
  split
  · have hn : n.val < r.val.length := by scalar_tac
    have hn' : n.val < (mmr r.val).length := by simp [mmr]; exact hn
    step as ⟨o, ho⟩
    subst ho
    cases hc : r.val[n.val] with
    | none =>
      have hm : (mmr r.val)[n.val]'hn' = none := by simp [mmr, hc]
      rw [Spec.History.place_none _ _ _ _ hn' hm]
      simp only [Option.isNone_none, ite_true]
      step*
      subst index_mut_back_post
      simp [mmr, List.map_set]
    | some p =>
      have hm : (mmr r.val)[n.val]'hn' = some (hashList p) := by simp [mmr, hc]
      rw [Spec.History.place_some _ _ _ _ _ hn' hm]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      unfold peak_or_zero
      step*
      step with concat2_spec p carry as ⟨v, hv⟩
      step with keccak_spec inst hK v.deref as ⟨c1, hc1⟩
      step as ⟨n1, hn1⟩
      have := mmr_append_loop_spec inst hK (r.set n none) c1 n1 (by simp; exact hr)
      subst index_mut_back_post
      apply WP.spec_mono this
      intro r' h'
      have e1 : mmr (r.set n none).val = (mmr r.val).set n.val none := by
        simp [mmr, List.map_set]
      have e2 : byteArr v.deref.val = ⟨(hashList p ++ hashList carry).toArray⟩ := by
        rw [byteArr_hash]; simp [hv, alloc.vec.Vec.deref, Slice.from_val]
      rw [h', hn1, hc1, e1, e2]
  · have hn : ¬ n.val < (mmr r.val).length := by simp [mmr]; scalar_tac
    rw [Spec.History.place_end _ _ _ _ hn]
    step*
    simp [r'_post, mmr]
termination_by r.length - n.val
decreasing_by all_goals scalar_tac

/-- $\mathcal{A}(\mathbf{r}, l, \mathcal{H}_K)$ (GP eq. `mmrappend`): the Rust `mmr_append r l` is jam-lean's
    `MMR.append`, for every Keccak parameter refining $\mathcal{H}_K$, when the belt can grow by one
    peak (`hr`, a capacity bound: a belt of $n$ peaks holds $2^n - 1$ items). -/
theorem mmr_append_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (r : alloc.vec.Vec (Option (Std.Array U8 32#usize))) (l : Std.Array U8 32#usize)
    (hr : r.length < Usize.max) :
    mmr_append inst r l ⦃ r' => mmr r'.val = JAM.MMR.append JAM.Keccak.keccak256 (mmr r.val) (hashList l) ⦄ := by
  unfold mmr_append
  rw [Spec.History.append_eq]
  exact mmr_append_loop_spec inst hK r l 0#usize hr

/-- `mmr_append` adds at most one peak, so a belt that has taken $k$ appends from empty has at most $k$
    peaks, and `hr` holds at block import for any chain of fewer than `usize::MAX` blocks. -/
theorem mmr_append_length {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (r : alloc.vec.Vec (Option (Std.Array U8 32#usize))) (l : Std.Array U8 32#usize)
    (hr : r.length < Usize.max) :
    mmr_append inst r l ⦃ r' => r'.length ≤ r.length + 1 ⦄ := by
  apply WP.spec_mono (mmr_append_spec inst hK r l hr)
  intro r' h
  have := Spec.History.append_length_le JAM.Keccak.keccak256 (mmr r.val) (hashList l)
  rw [← h] at this
  simpa [mmr] using this

theorem peak_loop_spec (m : alloc.vec.Vec U8) (k : Usize) (hm : m.length + (4 - k.val) ≤ Usize.max) :
    peak_hash_loop0 m k ⦃ m' => m'.val = m.val ++ PEAK.val.drop k.val ⦄ := by
  unfold peak_hash_loop0
  split
  · step*
    · simp [m1_post]; scalar_tac
    · rw [m'_post, m1_post, k1_post, i_post, List.append_assoc,
        List.drop_eq_getElem_cons (show k.val < PEAK.val.length by simp; scalar_tac)]
      rfl
  · have : 4 ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le (show PEAK.val.length ≤ k.val by simp; omega)]
termination_by 4 - k.val
decreasing_by all_goals scalar_tac

theorem copy_vec_spec (m ab : alloc.vec.Vec U8) (i : Usize)
    (hm : m.length + (ab.length - i.val) ≤ Usize.max) :
    peak_hash_loop1 m ab i ⦃ m' => m'.val = m.val ++ ab.val.drop i.val ⦄ := by
  unfold peak_hash_loop1
  simp only
  split
  · step*
    · simp [m1_post]; scalar_tac
    · rw [m'_post, m1_post, i3_post, i2_post, List.append_assoc,
        List.drop_eq_getElem_cons (show i.val < ab.val.length by scalar_tac)]
      rfl
  · simp [List.drop_eq_nil_of_le (show ab.val.length ≤ i.val by scalar_tac)]
termination_by ab.length - i.val
decreasing_by all_goals scalar_tac

theorem peak_prefix : PEAK.val.map (fun b => UInt8.ofNat b.val) = JAM.MMR.peakPrefix := by
  rw [Spec.History.peakPrefix_eq]; unfold PEAK; rfl

/-- $\mathcal{H}_K(\mathtt{\$peak} \frown a \frown b)$. -/
theorem peak_hash_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (a b : Std.Array U8 32#usize) :
    peak_hash inst a b ⦃ r => hashList r = Spec.History.peakStep (hashList a) (hashList b) ⦄ := by
  unfold peak_hash
  step with peak_loop_spec (alloc.vec.Vec.new U8) 0#usize (by simp; scalar_tac) as ⟨m, hm⟩
  step with concat2_spec a b as ⟨ab, hab⟩
  step with copy_vec_spec m ab 0#usize (by simp [hm, hab]; scalar_tac) as ⟨m1, hm1⟩
  step with keccak_spec inst hK m1.deref as ⟨r, hr⟩
  rw [hr, Spec.History.peakStep]
  congr 2
  apply ByteArray.ext
  simp [byteArr, hm1, hm, hab, alloc.vec.Vec.deref, Slice.from_val, ← peak_prefix, hashList]

/-- The super-peak fold's value from state `(seen, acc)` over the remaining present peaks `L`. -/
def spRes (seen : Bool) (acc : List UInt8) (L : List (List UInt8)) : List UInt8 :=
  if seen then L.foldl Spec.History.peakStep acc
  else match L with
    | [] => JAM.zeroHash
    | h0 :: rest => rest.foldl Spec.History.peakStep h0

theorem hashList_zero : hashList (Array.repeat 32#usize 0#u8) = JAM.zeroHash := by
  simp [hashList, JAM.zeroHash, Array.repeat, List.map_replicate]

theorem super_peak_loop_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (b : Slice (Option (Std.Array U8 32#usize))) (seen : Bool) (acc : Std.Array U8 32#usize) (i : Usize)
    (hacc : seen = false → hashList acc = JAM.zeroHash) :
    super_peak_loop inst b seen acc i ⦃ r =>
      hashList r = spRes seen (hashList acc) (((b.val.drop i.val).filterMap id).map hashList) ⦄ := by
  unfold super_peak_loop
  simp only
  split
  · have hi : i.val < b.val.length := by scalar_tac
    step as ⟨o, ho⟩
    subst ho
    rw [List.drop_eq_getElem_cons hi]
    unfold fold_peak
    cases hx : b.val[i.val] with
    | none =>
      simp only [bind_tc_ok]
      step*
      rw [r_post, i2_post]
      simp [hx]
    | some h =>
      cases seen with
      | true =>
        simp only [ite_true]
        step with peak_hash_spec inst hK acc h as ⟨a, ha⟩
        step*
        rw [r_post, i2_post, ha]
        simp [hx, spRes]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step*
        rw [r_post, i2_post]
        simp [hx, spRes]
  · have : b.val.length ≤ i.val := by scalar_tac
    simp only [List.drop_eq_nil_of_le this, List.filterMap_nil, List.map_nil, WP.spec_ok]
    cases seen
    · simp [spRes, hacc rfl]
    · simp [spRes]
termination_by b.length - i.val
decreasing_by all_goals scalar_tac

/-- $\mathcal{M}_R(\mathbf{b})$ (GP Appendix E): the Rust `super_peak b` is jam-lean's `MMR.superPeak`, for
    every Keccak parameter refining $\mathcal{H}_K$. -/
theorem super_peak_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (b : Slice (Option (Std.Array U8 32#usize))) :
    super_peak inst b ⦃ r => hashList r = JAM.MMR.superPeak (mmr b.val) ⦄ := by
  unfold super_peak
  have := super_peak_loop_spec inst hK b false (Array.repeat 32#usize 0#u8) 0#usize
    (fun _ => hashList_zero)
  apply WP.spec_mono this
  intro r hr
  rw [hr, Spec.History.superPeak_eq]
  have : (mmr b.val).filterMap id = (b.val.filterMap id).map hashList := by
    simp only [mmr]
    induction b.val with
    | nil => rfl
    | cons x xs ih => cases x <;> simp_all
  have h0 : (0#usize).val = 0 := rfl
  rw [this]
  simp only [h0, List.drop_zero, spRes, Bool.false_eq_true, ite_false]
  cases b.val.filterMap id <;> rfl

theorem append_all_loop_spec (out : alloc.vec.Vec U8) (src : Slice U8) (i : Usize)
    (hm : out.length + (src.length - i.val) ≤ Usize.max) :
    append_all_loop out src i ⦃ o => o.val = out.val ++ src.val.drop i.val ⦄ := by
  unfold append_all_loop
  simp only
  split
  · step*
    · simp [out1_post]; scalar_tac
    · rw [o_post, out1_post, i3_post, i2_post, List.append_assoc,
        List.drop_eq_getElem_cons (show i.val < src.val.length by scalar_tac)]
      rfl
  · simp [List.drop_eq_nil_of_le (show src.val.length ≤ i.val by scalar_tac)]
termination_by src.length - i.val
decreasing_by all_goals scalar_tac

/-- Appending a slice of octets. -/
theorem append_all_spec (out : alloc.vec.Vec U8) (src : Slice U8)
    (hm : out.length + src.length ≤ Usize.max) :
    append_all out src ⦃ o => o.val = out.val ++ src.val ⦄ := by
  unfold append_all
  simpa using append_all_loop_spec out src 0#usize (by simpa using hm)

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem deref_len {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).length = v.length := by
  simp [alloc.vec.Vec.deref]

theorem clone_vec_u8 (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ w => w.val = v.val ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) (fun _ _ => rfl)
  simp_all [alloc.vec.Vec.val]

theorem to_vec_u8 (s : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ w => w.val = s.val ⦄ := by
  step*
  rw [s_post]; rfl

theorem node_prefix : NODE.val.map (fun b => UInt8.ofNat b.val) = JAM.Merkle.nodePrefix := by
  rw [Spec.History.nodePrefix_eq]; unfold NODE; rfl

/-- The items of a Merkle root, as jam-lean's octet sequences. -/
abbrev items (v : Slice (alloc.vec.Vec U8)) : List (List UInt8) := v.val.map bytes

theorem bytes_hash (a : Std.Array U8 32#usize) (w : alloc.vec.Vec U8) (h : w.val = a.val) :
    bytes w = hashList a := by
  simp [bytes, hashList, h]

theorem usize_big : 2 ^ 31 + 4 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- Every item of a Merkle root is at most $2^{30}$ octets (so the node messages fit in memory). -/
def ItemsSmall (v : Slice (alloc.vec.Vec U8)) : Prop := ∀ x ∈ v.val, x.length ≤ 2 ^ 30

theorem bytes_length (w : alloc.vec.Vec U8) : (bytes w).length = w.length := by simp [bytes]

theorem merkle_node_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (fuel : Usize) (v : Slice (alloc.vec.Vec U8)) (lo hi : Usize) (hhi : hi.val ≤ v.length)
    (hv : ItemsSmall v) :
    merkle_node inst fuel v lo hi ⦃ o =>
      bytes o = JAM.Merkle.node JAM.Keccak.keccak256 fuel.val (((items v).drop lo.val).take (hi.val - lo.val)) ∧
        o.length ≤ 2 ^ 30 ⦄ := by
  have hbig := usize_big
  unfold merkle_node
  split
  · rename_i hle
    have : hi.val - lo.val = 0 := by scalar_tac
    simp only [this, List.take_zero, Spec.History.node_nil]
    step as ⟨s, s_post⟩
    apply WP.spec_mono (to_vec_u8 s)
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [bytes_hash (Array.repeat 32#usize 0#u8) w (by rw [hw, s_post]; rfl), hashList_zero]
    · simp [alloc.vec.Vec.length, hw, s_post]
  · rename_i hlt
    step as ⟨n, hn⟩
    split
    · rename_i h1
      have hn1 : hi.val - lo.val = 1 := by rw [← hn, h1]; rfl
      have hlo : lo.val < v.val.length := by scalar_tac
      have hL : ((items v).drop lo.val).take (hi.val - lo.val) = [bytes (v.val[lo.val])] := by
        rw [hn1, List.drop_eq_getElem_cons (by simp; exact hlo)]; simp
      rw [hL, Spec.History.node_single]
      step as ⟨x, hx⟩
      subst hx
      step with clone_vec_u8 _ as ⟨w, hw⟩
      refine ⟨by simp [bytes, hw], ?_⟩
      have := hv _ (List.getElem_mem hlo)
      simp only [alloc.vec.Vec.length] at this ⊢; rw [hw]; exact this
    · rename_i h1
      have hn2 : 2 ≤ hi.val - lo.val := by
        have : n.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        scalar_tac
      have hvl : hi.val ≤ v.val.length := by scalar_tac
      have hlen : (((items v).drop lo.val).take (hi.val - lo.val)).length = hi.val - lo.val := by
        simp; omega
      split
      · rename_i hf
        have : fuel.val = 0 := by simp [hf]
        rw [this, Spec.History.node_zero _ _ (by rw [hlen]; exact hn2)]
        step as ⟨s, s_post⟩
        apply WP.spec_mono (to_vec_u8 s)
        intro w hw
        refine ⟨?_, ?_⟩
        · rw [bytes_hash (Array.repeat 32#usize 0#u8) w (by rw [hw, s_post]; rfl), hashList_zero]
        · simp [alloc.vec.Vec.length, hw, s_post]
      · rename_i hf
        have hf' : fuel.val = (fuel.val - 1) + 1 := by
          have : fuel.val ≠ 0 := fun h => hf (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        rw [hf', Spec.History.node_succ _ _ _ (by rw [hlen]; exact hn2), hlen]
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨mid, hmid⟩
        have hmv : mid.val = lo.val + ((hi.val - lo.val) + 1) / 2 := by
          omega
        have hT : (((items v).drop lo.val).take (hi.val - lo.val)).take ((hi.val - lo.val + 1) / 2) =
            ((items v).drop lo.val).take (mid.val - lo.val) := by
          rw [List.take_take]; congr 1; omega
        have hD : (((items v).drop lo.val).take (hi.val - lo.val)).drop ((hi.val - lo.val + 1) / 2) =
            ((items v).drop mid.val).take (hi.val - mid.val) := by
          have h1 : hi.val - lo.val - (hi.val - lo.val + 1) / 2 = hi.val - mid.val := by omega
          rw [List.drop_take, List.drop_drop, h1]; congr 2; omega
        rw [hT, hD]
        clear hT hD
        have hmle : mid.val ≤ v.length := by have := hhi; omega
        step as ⟨s, s_post⟩
        have hsl : s.val.length = 4 := by rw [s_post]; simp [Array.to_slice]
        step with append_all_spec (alloc.vec.Vec.new U8) s (by first | (simp [hsl]; done) | (simp [hsl]; omega)) as ⟨m, hm⟩
        have hml : m.val.length = 4 := by rw [hm]; simp [hsl]
        step as ⟨i4, hi4⟩
        have hi4' : i4.val = fuel.val - 1 := by rw [hi4]
        step with merkle_node_spec inst hK i4 v lo mid hmle hv as ⟨v1, hv1, hv1l⟩
        have hlv : ∀ w : alloc.vec.Vec U8, w.length = w.val.length := fun _ => rfl
        step with append_all_spec m v1.deref (by rw [deref_len, hlv, hlv, hml]; rw [hlv] at hv1l; omega) as ⟨m1, hm1⟩
        have hml1 : m1.val.length ≤ 4 + 2 ^ 30 := by
          rw [hm1, deref_val, List.length_append, hml]; rw [hlv] at hv1l; omega
        step with merkle_node_spec inst hK i4 v mid hi hhi hv as ⟨v2, hv2, hv2l⟩
        step with append_all_spec m1 v2.deref (by rw [deref_len, hlv, hlv]; rw [hlv] at hv2l; omega) as ⟨m2, hm2⟩
        step with keccak_spec inst hK m2.deref as ⟨a, ha⟩
        step as ⟨s4, hs4⟩
        apply WP.spec_mono (to_vec_u8 s4)
        intro w hw
        refine ⟨?_, ?_⟩
        · rw [bytes_hash a w (by rw [hw, hs4]; simp [Array.to_slice]), ha, ← hi4', ← hv1, ← hv2]
          have e : byteArr m2.deref.val =
              ⟨(JAM.Merkle.nodePrefix ++ bytes v1 ++ bytes v2).toArray⟩ := by
            apply ByteArray.ext
            simp only [byteArr, deref_val, hm2, hm1, hm, s_post, ← node_prefix, bytes]
            simp [Array.to_slice]
          rw [e]
        · rw [hlv, hw, hs4]; simp [Array.to_slice]
termination_by fuel.val
decreasing_by all_goals omega

theorem byteArr_bytes (w : alloc.vec.Vec U8) : byteArr w.val = ⟨(bytes w).toArray⟩ := by
  simp [byteArr, bytes]

/-- $\mathcal{M}_B(\mathbf{v}, \mathcal{H}_K)$ (GP eq. `simplemerkleroot`): the Rust `merkle_root v` is
    jam-lean's `Merkle.root`, for every Keccak parameter refining $\mathcal{H}_K$, when every item is
    at most $2^{30}$ octets (`ItemsSmall`; the accumulation outputs are 36). -/
theorem merkle_root_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (v : Slice (alloc.vec.Vec U8)) (hv : ItemsSmall v) :
    merkle_root inst v ⦃ r => hashList r = JAM.Merkle.root JAM.Keccak.keccak256 (items v) ⦄ := by
  have hbig := usize_big
  have hlv : ∀ w : alloc.vec.Vec U8, w.length = w.val.length := fun _ => rfl
  unfold merkle_root
  simp only
  split
  · rename_i h0
    have : v.val = [] := by have : v.val.length = 0 := by scalar_tac
                            exact List.eq_nil_of_length_eq_zero this
    simp only [WP.spec_ok, items, this, List.map_nil]
    rw [Spec.History.root_ne_single _ _ (by simp), List.length_nil, Spec.History.node_nil, hashList_zero]
  · split
    · rename_i h0 h1
      have hl : v.val.length = 1 := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, v.val = [x] := List.length_eq_one_iff.mp hl
      step as ⟨y, hy⟩
      have hyx : y = x := by simp [hy, hx]
      subst hyx
      step with keccak_spec inst hK y.deref as ⟨r, hr⟩
      rw [hr, items, hx, List.map_singleton, Spec.History.root_single, deref_val, byteArr_bytes]
    · rename_i h0 h1
      have hn2 : 2 ≤ v.val.length := by
        have : v.len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        have : v.len.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        scalar_tac
      have hlen : (items v).length = v.val.length := by simp
      rw [Spec.History.root_ne_single _ _ (by rw [hlen]; omega), hlen,
        show v.val.length = (v.val.length - 1) + 1 by omega,
        Spec.History.node_succ _ _ _ (by rw [hlen]; omega), hlen]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨mid, hmid⟩
      have hmv : mid.val = (v.val.length + 1) / 2 := by scalar_tac
      step as ⟨s, s_post⟩
      have hsl : s.val.length = 4 := by rw [s_post]; simp [Array.to_slice]
      step with append_all_spec (alloc.vec.Vec.new U8) s
        (by first | (simp [hsl]; done) | (simp [hsl]; omega)) as ⟨m, hm⟩
      have hml : m.val.length = 4 := by rw [hm]; simp [hsl]
      step as ⟨i2, hi2⟩
      have hmle : mid.val ≤ v.length := by scalar_tac
      step with merkle_node_spec inst hK i2 v 0#usize mid hmle hv as ⟨v1, hv1, hv1l⟩
      step with append_all_spec m v1.deref
        (by rw [deref_len, hlv, hlv, hml]; rw [hlv] at hv1l; omega) as ⟨m1, hm1⟩
      have hml1 : m1.val.length ≤ 4 + 2 ^ 30 := by
        rw [hm1, deref_val, List.length_append, hml]; rw [hlv] at hv1l; omega
      step with merkle_node_spec inst hK i2 v mid v.len (by scalar_tac) hv as ⟨v2, hv2, hv2l⟩
      step with append_all_spec m1 v2.deref
        (by rw [deref_len, hlv, hlv]; rw [hlv] at hv2l; omega) as ⟨m2, hm2⟩
      step with keccak_spec inst hK m2.deref as ⟨r, hr⟩
      rw [hr]
      have hi2' : i2.val = v.val.length - 1 := by scalar_tac
      have e : byteArr m2.deref.val =
          ⟨(JAM.Merkle.nodePrefix ++
            JAM.Merkle.node JAM.Keccak.keccak256 (v.val.length - 1) ((items v).take ((v.val.length + 1) / 2)) ++
            JAM.Merkle.node JAM.Keccak.keccak256 (v.val.length - 1) ((items v).drop ((v.val.length + 1) / 2))).toArray⟩ := by
        have h1 : (items v).take ((v.val.length + 1) / 2) = List.take (mid.val - 0) (List.drop 0 (items v)) := by
          simp [hmv]
        have h2 : (items v).drop ((v.val.length + 1) / 2) = ((items v).drop mid.val).take (v.len.val - mid.val) := by
          rw [hmv, List.take_of_length_le]; simp
        rw [h1, h2, ← hi2', ← hv1, ← hv2]
        apply ByteArray.ext
        simp only [byteArr, deref_val, hm2, hm1, hm, s_post, ← node_prefix, bytes]
        simp [Array.to_slice]
      rw [e]

/-- The accumulation-output item $\mathcal{E}_4(s) \frown h$. -/
theorem acc_output_item_spec (o : AccOutput) :
    acc_output_item o ⦃ m => bytes m = JAM.Codec.fixed 4 (accOutput o).1 ++ (accOutput o).2 ∧
      m.length = 36 ⦄ := by
  unfold acc_output_item
  step*
  · simp [m2_post, m1_post, m_post]; scalar_tac
  · have hs : s.val = o.hash.val := by rw [s_post]; simp [Array.to_slice]
    step with append_all_spec m3 s (by simp [m3_post, m2_post, m1_post, m_post, hs]; scalar_tac) as ⟨m, hm⟩
    have hc : ∀ x : U32, x.val < 256 → (UInt8.ofNat (UScalar.cast UScalarTy.U8 x).val) = UInt8.ofNat x.val := by
      intro x hx; congr 1; simp only [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]; omega
    refine ⟨?_, ?_⟩
    · rw [Spec.History.fixed4_eq]
      simp only [bytes, hm, m3_post, m2_post, m1_post, m_post, hs, accOutput, hashList]
      simp only [List.nil_append, List.cons_append, List.map_cons, List.map_append, List.singleton_append]
      rw [i1_post, i4_post, i7_post, i10_post, hc i (by scalar_tac), hc i3 (by scalar_tac),
        hc i6 (by scalar_tac), hc i9 (by scalar_tac), i_post, i3_post, i2_post, i6_post, i5_post,
        i9_post, i8_post]
      simp [Nat.div_div_eq_div_mul]
    · simp [alloc.vec.Vec.length, hm, m3_post, m2_post, m1_post, m_post, hs]

/-- jam-lean's item of an accumulation output: $\mathcal{E}_4(s) \frown h$. -/
abbrev accItem (p : Nat × List UInt8) : List UInt8 := JAM.Codec.fixed 4 p.1 ++ p.2

theorem acc_out_root_loop_spec (theta : Slice AccOutput) (items : alloc.vec.Vec (alloc.vec.Vec U8))
    (i : Usize) (hitems : items.length + (theta.length - i.val) ≤ Usize.max)
    (hsmall : ∀ x ∈ items.val, x.length ≤ 2 ^ 30) :
    acc_out_root_loop theta items i ⦃ out =>
      out.val.map bytes = items.val.map bytes ++ ((theta.val.drop i.val).map accOutput).map accItem ∧
        ∀ x ∈ out.val, x.length ≤ 2 ^ 30 ⦄ := by
  unfold acc_out_root_loop
  simp only
  split
  · have hi : i.val < theta.val.length := by scalar_tac
    step as ⟨a, ha⟩
    subst ha
    step with acc_output_item_spec _ as ⟨v, hv, hvl⟩
    step*
    · simp [items1_post]; scalar_tac
    · intro x hx
      simp only [items1_post, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hsmall x hx
      · rw [hvl]; norm_num
    · have h1 := out_post
      refine ⟨?_, by assumption⟩
      rw [h1, items1_post, i2_post, List.drop_eq_getElem_cons hi]
      simp only [List.map_append, List.map_cons, List.map_nil, hv, List.append_assoc,
        List.singleton_append]
  · have : theta.val.length ≤ i.val := by scalar_tac
    simp only [List.drop_eq_nil_of_le this, List.map_nil, List.append_nil, WP.spec_ok, true_and]
    exact hsmall
termination_by theta.length - i.val
decreasing_by all_goals scalar_tac

/-- The accumulation-output root (GP v0.8.1 eq. `accoutbeltdef`): the Rust `acc_out_root theta` is
    jam-lean's `accOutRoot`, for every Keccak parameter refining $\mathcal{H}_K$. No other hypotheses. -/
theorem acc_out_root_spec {K : Type} (inst : jam_hash.Keccak256 K) (hK : KeccakRefines inst.keccak256)
    (theta : Slice AccOutput) :
    acc_out_root inst theta ⦃ r => hashList r = JAM.accOutRoot (theta.val.map accOutput) ⦄ := by
  unfold acc_out_root
  step with acc_out_root_loop_spec theta (alloc.vec.Vec.new _) 0#usize (by simp)
    (by simp) as ⟨items, hitems, hsmall⟩
  have hs : ItemsSmall items.deref := by
    intro x hx; rw [deref_val] at hx; exact hsmall x hx
  apply WP.spec_mono (merkle_root_spec inst hK items.deref hs)
  intro r hr
  rw [hr, Spec.History.accOutRoot_eq, Refines.JamHistory.items, deref_val, hitems]
  simp [accItem, Function.comp_def]

open Bridge.JamCollections Refines.JamCollections in
/-- A map insertion grows the entry vector by at most one. -/
theorem map_len_insert_le (m m' : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (k v : Std.Array U8 32#usize) (h : MapInv octets32 m) (h' : MapInv octets32 m')
    (he : sortedMap octets32 octets32 m' = (sortedMap octets32 octets32 m).insert (octets32 k) (octets32 v)) :
    m'.val.length ≤ m.val.length + 1 := by
  have e1 := congrArg List.length (sortedMap_toList octets32 octets32 m h)
  have e2 := congrArg List.length (sortedMap_toList octets32 octets32 m' h')
  rw [Std.ExtTreeMap.length_toList, List.length_map] at e1 e2
  rw [← e1, ← e2, he]
  exact Std.ExtTreeMap.size_insert_le

/-- One insertion of the fold building $\mathbf{p}$. -/
abbrev insStep (acc : JAM.OctetDict) (p : List UInt8 × List UInt8) : JAM.OctetDict := acc.insert p.1 p.2

open Bridge.JamCollections Refines.JamCollections in
theorem reported_map_loop_spec (r : Slice Reported)
    (m : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize)) (i : Usize)
    (hm : MapInv octets32 m) (hcap : m.val.length + (r.length - i.val) ≤ Usize.max) :
    reported_map_loop r m i ⦃ m' =>
      sortedMap octets32 octets32 m' = ((r.val.drop i.val).map reported).foldl insStep (sortedMap octets32 octets32 m) ∧
        MapInv octets32 m' ⦄ := by
  unfold reported_map_loop
  simp only
  split
  · have hi : i.val < r.val.length := by scalar_tac
    step as ⟨x, hx⟩
    subst hx
    step with sortedMap_insert_spec _ octets32 octets32 octets32_keyRefines m _ _ hm (by scalar_tac)
      as ⟨m1, hm1, hinv1⟩
    have hl := map_len_insert_le m m1 _ _ hm hinv1 hm1
    step as ⟨i2, hi2⟩
    have := reported_map_loop_spec r m1 i2 hinv1 (by scalar_tac)
    apply WP.spec_mono this
    intro m' ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1, hi2, hm1, List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons]
    simp [reported, insStep, hashList_eq_octets32]
  · have : r.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, hm]
termination_by r.length - i.val
decreasing_by all_goals scalar_tac

open Bridge.JamCollections Refines.JamCollections in
/-- $\mathbf{p}$: the Rust `reported_map r` is jam-lean's `ofList` of the reported pairs (a later pair for
    the same package wins), and carries the map invariant. No hypotheses. -/
theorem reported_map_spec (r : Slice Reported) :
    reported_map r ⦃ m =>
      sortedMap octets32 octets32 m = Std.ExtTreeMap.ofList (r.val.map reported) ∧ MapInv octets32 m ⦄ := by
  unfold reported_map
  step with sortedMap_empty_spec _ octets32 octets32 as ⟨m, hm0, hinv⟩
  have hlen : m.val.length = 0 := by
    have := congrArg List.length (sortedMap_toList octets32 octets32 m hinv)
    rw [hm0] at this; simpa using this.symm
  apply WP.spec_mono (reported_map_loop_spec r m 0#usize hinv (by rw [hlen]; scalar_tac))
  intro m' ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  rw [h1, hm0, Std.ExtTreeMap.ofList_eq_foldl]
  simp

theorem set_last_eq {α : Type} (l : List α) (x : α) (h : l ≠ []) :
    l.set (l.length - 1) x = l.dropLast ++ [x] := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.set_cons_succ, List.dropLast_cons₂,
        List.cons_append]
      congr 1
      have := ih (by simp)
      simpa using this

/-- $\beta_H^\dagger$ (GP eq. `correctlaststateroot`): the Rust `with_parent_root h r` is jam-lean's
    `Recent.withParentRoot`; every entry's reported map is an input entry's. No hypotheses. -/
theorem with_parent_root_spec (h : alloc.vec.Vec jam_codec.RecentBlock) (root : Std.Array U8 32#usize) :
    with_parent_root h root ⦃ out =>
      out.val.map recentBlock = JAM.Recent.withParentRoot (h.val.map recentBlock) (hashList root) ∧
        ∀ x ∈ out.val, ∃ y ∈ h.val, x.reported = y.reported ⦄ := by
  unfold with_parent_root
  simp only
  split
  · have hn : 0 < h.val.length := by scalar_tac
    step*
    have hne : h.val ≠ [] := List.ne_nil_of_length_pos hn
    have hlast : (h.val.map recentBlock).getLast? = some (recentBlock (h.val[h.val.length - 1])) := by
      rw [List.getLast?_eq_getElem?]
      simp only [List.length_map, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hil : i.val = h.val.length - 1 := by scalar_tac
    rw [Spec.History.withParentRoot_eq, hlast]
    simp only
    rw [index_mut_back_post]
    simp only [alloc.vec.Vec.set_val_eq, hil]
    refine ⟨?_, ?_⟩
    · have e := set_last_eq (h.val.map recentBlock) (recentBlock { rb with state_root := root })
        (by simpa using hne)
      rw [List.length_map] at e
      rw [List.map_set, e]
      simp [recentBlock, rb_post, hil]
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact ⟨x, hx, rfl⟩
      · exact ⟨h.val[i.val]'(by omega), List.getElem_mem _, by rw [rb_post]⟩
  · have : h.val = [] := by
      have : h.val.length = 0 := by scalar_tac
      exact List.eq_nil_of_length_eq_zero this
    rw [Spec.History.withParentRoot_eq]
    simp only [WP.spec_ok, this, List.map_nil, List.getLast?_nil]
    simp

theorem keep_last_loop_spec (h out : alloc.vec.Vec jam_codec.RecentBlock) (len i : Usize) (hlen : len.val = h.length)
    (hout : out.length + (len.val - i.val) ≤ Usize.max) :
    keep_last_loop h out len i ⦃ out' => out'.val = out.val ++ h.val.drop i.val ⦄ := by
  unfold keep_last_loop
  split
  · have hi : i.val < h.val.length := by scalar_tac
    unfold placeholder jam_collections.SortedMap.empty
    step*
    · rw [index_mut_back_post]; simp [hlen, alloc.vec.Vec.length]
    · simp [out1_post]; scalar_tac
    · rw [out'_post, out1_post, i1_post, index_mut_back_post, List.append_assoc,
        List.drop_eq_getElem_cons hi, rb_post]
      simp only [alloc.vec.Vec.set_val_eq, List.singleton_append]
      congr 2
      rw [List.drop_set_of_lt (by omega)]
  · simp [List.drop_eq_nil_of_le (show h.val.length ≤ i.val by scalar_tac)]
termination_by len.val - i.val
decreasing_by all_goals scalar_tac

/-- The last `n` of `h ⌢ [e]`. No hypotheses (nothing can overflow). -/
theorem keep_last_spec (h : alloc.vec.Vec jam_codec.RecentBlock) (e : jam_codec.RecentBlock) (n : Usize) :
    keep_last h e n ⦃ out => out.val = (h.val ++ [e]).drop ((h.val.length + 1) - n.val) ⦄ := by
  unfold keep_last
  split
  · rename_i hn
    have : n.val = 0 := by simp [hn]
    simp [this]
  · rename_i hn
    have hn' : n.val ≠ 0 := fun h0 => hn (UScalar.eq_of_val_eq (by simp [h0]))
    step as ⟨room, hroom⟩
    step*
    split
    · rename_i hgt
      step as ⟨i, hi⟩
      step with keep_last_loop_spec h (alloc.vec.Vec.new _) h.len i (by simp) (by simp; scalar_tac)
        as ⟨o1, ho1⟩
      step as ⟨o2, ho2⟩
      · simp [ho1]; scalar_tac
      · have hk : h.val.length + 1 - n.val ≤ h.val.length := by scalar_tac
        have hi' : i.val = h.val.length + 1 - n.val := by scalar_tac
        rw [ho2, ho1, List.drop_append_of_le_length hk, hi']
        simp
    · rename_i hle
      step with keep_last_loop_spec h (alloc.vec.Vec.new _) h.len 0#usize (by simp) (by simp)
        as ⟨o1, ho1⟩
      step as ⟨o2, ho2⟩
      have hk : h.val.length + 1 - n.val = 0 := by scalar_tac
      rw [ho2, ho1, hk]
      simp

open Bridge.JamCollections in
/-- $\beta'$ from $\beta_H^\dagger$ and $\beta_B$ (GP v0.8.1 §7): with `recent_len` = $\mathsf{H}$, the Rust
    `recent_history_of` gives jam-lean's `recentHistoryOf` history and belt, for every Keccak parameter
    refining $\mathcal{H}_K$, when the belt can grow by one peak (`hbelt`). Every output entry's reported
    map carries the map invariant when the input entries' do (the new entry's is built by
    `reported_map`). -/
theorem recent_history_of_spec {K : Type} (params : JAM.Params) (inst : jam_hash.Keccak256 K)
    (hK : KeccakRefines inst.keccak256) (recentLen : Usize) (dagger : alloc.vec.Vec jam_codec.RecentBlock)
    (belt : alloc.vec.Vec (Option (Std.Array U8 32#usize))) (i : HistoryInput)
    (hH : params.recentHistoryLen = recentLen.val) (hbelt : belt.length < Usize.max) :
    recent_history_of inst recentLen dagger belt i ⦃ p =>
      p.1.val.map recentBlock =
          (JAM.recentHistoryOf params (dagger.val.map recentBlock) (mmr belt.val) (historyInput i)).history ∧
        mmr p.2.val =
          (JAM.recentHistoryOf params (dagger.val.map recentBlock) (mmr belt.val) (historyInput i)).belt ∧
        ((∀ x ∈ dagger.val, MapInv octets32 x.reported) → ∀ x ∈ p.1.val, MapInv octets32 x.reported) ⦄ := by
  unfold recent_history_of
  step with mmr_append_spec inst hK belt i.acc_root hbelt as ⟨belt2, hb2⟩
  step with super_peak_spec inst hK belt2.deref as ⟨a1, ha1⟩
  step with reported_map_spec i.reported.deref as ⟨sm, hsm, hinv⟩
  step with keep_last_spec dagger _ recentLen as ⟨v, hv⟩
  rw [Spec.History.recentHistoryOf_eq]
  simp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, List.map_drop, List.map_append, hH]
    simp only [List.map_cons, List.map_nil, List.length_append, List.length_map, List.length_singleton]
    simp only [recentBlock, historyInput, hashList_zero, ha1, hb2, hsm, deref_val]
  · rw [hb2]; rfl
  · intro hall x hx
    rw [hv] at hx
    have := List.mem_of_mem_drop hx
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with hx | rfl
    · exact hall x hx
    · exact hinv

/-! ## The belt's encoding $\mathcal{E}_M$ -/

theorem encode_mmr_loop_spec (b : Slice (Option (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (i : Usize) (hi : i.val ≤ b.val.length)
    (hlen : out.val.length + 33 * (b.val.length - i.val) ≤ Usize.max) :
    encode_mmr_loop b out i ⦃ out' => bytes out' =
      bytes out ++ (((b.val.drop i.val).map (Option.map hashList)).map (JAM.Codec.opt id)).flatten ⦄ := by
  unfold encode_mmr_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨o, ho⟩
    have hd : b.val.drop i.val = o :: b.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by scalar_tac), ho]
    rw [hd]
    cases o with
    | none =>
      step as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      step with encode_mmr_loop_spec b out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hi2]
      simp [Spec.History.opt_none, bytes, hout1]
    | some h =>
      step as ⟨out2, hout2⟩
      step with Refines.JamCodec.encode_hash_spec h out2 (by simp [hout2]; scalar_tac) as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      have hl : out1.val.length = out.val.length + 33 := by
        have := congrArg List.length hout1
        simp [bytes, hout2, Spec.Codec.blob_eq] at this; omega
      step with encode_mmr_loop_spec b out1 i2 (by scalar_tac) (by rw [hl]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hout1, hi2]
      simp [Spec.History.opt_some, bytes, hout2, Spec.Codec.blob_eq, hashList]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
termination_by b.val.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `encode_mmr` appends $\mathcal{E}_M$ of the bridged belt (jam-lean `MMR.encode`). -/
@[step] theorem encode_mmr_spec (b : Slice (Option (Std.Array U8 32#usize))) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 9 + 33 * b.val.length ≤ Usize.max) :
    encode_mmr b out ⦃ out' => bytes out' = bytes out ++ JAM.MMR.encode (mmr b.val) ⦄ := by
  unfold encode_mmr
  step as ⟨n, hn⟩
  step with Refines.JamCodec.encode_nat_spec n out (by scalar_tac) as ⟨out1, hout1⟩
  have hl : out1.val.length ≤ out.val.length + 9 := by
    have := congrArg List.length hout1
    have h9 := Spec.Codec.length_nat_le n.val
    simp [bytes] at this; omega
  step with encode_mmr_loop_spec b out1 0#usize (by simp) (by simp; omega) as ⟨r, hr⟩
  rw [hr, hout1, Spec.History.mmrEncode_eq, mmr, List.length_map]
  have : n.val = b.val.length := by rw [hn]; simp
  simp [this]

/-! ## The hypotheses are satisfiable

With jam-lean's own Keccak as the parameter (`Bridge.keccakModel`), each theorem applies. -/

/-- jam-lean's Keccak as a `Keccak256` instance. -/
def keccakInst : jam_hash.Keccak256 Unit := ⟨keccakModel⟩

theorem mmr_append_model (r : alloc.vec.Vec (Option (Std.Array U8 32#usize))) (l : Std.Array U8 32#usize)
    (hr : r.length < Usize.max) :
    mmr_append keccakInst r l ⦃ r' => mmr r'.val = JAM.MMR.append JAM.Keccak.keccak256 (mmr r.val) (hashList l) ⦄ :=
  mmr_append_spec keccakInst keccakRefines_model r l hr

theorem super_peak_model (b : Slice (Option (Std.Array U8 32#usize))) :
    super_peak keccakInst b ⦃ r => hashList r = JAM.MMR.superPeak (mmr b.val) ⦄ :=
  super_peak_spec keccakInst keccakRefines_model b

theorem merkle_root_model (v : Slice (alloc.vec.Vec U8)) (hv : ItemsSmall v) :
    merkle_root keccakInst v ⦃ r => hashList r = JAM.Merkle.root JAM.Keccak.keccak256 (items v) ⦄ :=
  merkle_root_spec keccakInst keccakRefines_model v hv

theorem acc_out_root_model (theta : Slice AccOutput) :
    acc_out_root keccakInst theta ⦃ r => hashList r = JAM.accOutRoot (theta.val.map accOutput) ⦄ :=
  acc_out_root_spec keccakInst keccakRefines_model theta

open Bridge.JamCollections in
/-- `recent_history_of_spec` at jam-lean's tiny chain ($\mathsf{H} = 8$) with jam-lean's Keccak: both
    the parameter hypothesis and the Keccak hypothesis are satisfiable. -/
theorem recent_history_of_model (dagger : alloc.vec.Vec jam_codec.RecentBlock)
    (belt : alloc.vec.Vec (Option (Std.Array U8 32#usize))) (i : HistoryInput)
    (hbelt : belt.length < Usize.max) :
    recent_history_of keccakInst 8#usize dagger belt i ⦃ p =>
      p.1.val.map recentBlock =
          (JAM.recentHistoryOf JAM.Params.tiny (dagger.val.map recentBlock) (mmr belt.val) (historyInput i)).history ∧
        mmr p.2.val =
          (JAM.recentHistoryOf JAM.Params.tiny (dagger.val.map recentBlock) (mmr belt.val) (historyInput i)).belt ∧
        ((∀ x ∈ dagger.val, MapInv octets32 x.reported) → ∀ x ∈ p.1.val, MapInv octets32 x.reported) ⦄ :=
  recent_history_of_spec JAM.Params.tiny keccakInst keccakRefines_model 8#usize dagger belt i rfl hbelt

open Bridge.JamCollections in
/-- `recent_history_of_spec` with Keccak discharged by theorem: at jam-hash's proved `Keccak`
    (`Refines.JamHash.Keccak.keccak_keccakRefines`), only `hH` and the capacity bound `hbelt` remain. -/
theorem recent_history_of_keccak (params : JAM.Params) (recentLen : Usize)
    (dagger : alloc.vec.Vec jam_codec.RecentBlock) (belt : alloc.vec.Vec (Option (Std.Array U8 32#usize)))
    (i : HistoryInput) (hH : params.recentHistoryLen = recentLen.val) (hbelt : belt.length < Usize.max) :
    recent_history_of jam_hash.keccak.Keccak.Insts.Jam_hashKeccak256 recentLen dagger belt i ⦃ p =>
      p.1.val.map recentBlock =
          (JAM.recentHistoryOf params (dagger.val.map recentBlock) (mmr belt.val) (historyInput i)).history ∧
        mmr p.2.val =
          (JAM.recentHistoryOf params (dagger.val.map recentBlock) (mmr belt.val) (historyInput i)).belt ∧
        ((∀ x ∈ dagger.val, MapInv octets32 x.reported) → ∀ x ∈ p.1.val, MapInv octets32 x.reported) ⦄ :=
  recent_history_of_spec params _ Refines.JamHash.Keccak.keccak_keccakRefines recentLen dagger belt i hH hbelt

end Refines.JamHistory
