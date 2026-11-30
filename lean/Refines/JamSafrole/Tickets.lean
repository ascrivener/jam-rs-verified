import Refines.JamSafrole.Basic

/-! # Safrole (`crates/jam-safrole`): contexts and ticket helpers

The ticket context, the order and membership checks, and the capped stable insertion that builds
$\gamma'_A$. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamSafrole

open jam_safrole Bridge Spec.Safrole

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem to_slice_val {α : Type} {n : Usize} (a : Std.Array α n) : (Std.Array.to_slice a).val = a.val := by
  simp [Std.Array.to_slice]

@[step] theorem concat_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    concat a b ⦃ m => m.val = a.val ++ b.val ⦄ := by
  unfold concat
  step as ⟨m, hm⟩
  step with extend_from_slice_u8_spec m b (by rw [hm]; simpa using h) as ⟨m1, hm1⟩
  rw [hm1, hm]; simp

theorem X_TICKET_bytes : (X_TICKET.val.map fun b => UInt8.ofNat b.val) = JAM.Xticket := by
  rw [Xticket_eq]; unfold X_TICKET; simp [Std.Array.make]
theorem X_FALLBACK_bytes : (X_FALLBACK.val.map fun b => UInt8.ofNat b.val) = JAM.Xfallback := by
  rw [Xfallback_eq]; unfold X_FALLBACK; simp [Std.Array.make]
theorem X_ENTROPY_bytes : (X_ENTROPY.val.map fun b => UInt8.ofNat b.val) = JAM.Xentropy := by
  rw [Xentropy_eq]; unfold X_ENTROPY; simp [Std.Array.make]

/-- A short context or message leaves the Bandersnatch verifiers' 300 octets of room (the guard of
    `BsVrfRefines`/`BsRingRefines`). -/
theorem fits300 {n : Nat} (h : n ≤ 1000) : n + 300 ≤ Usize.max := by
  rcases Usize.bounds_eq with e | e <;> simp [e, U32.max, U64.max, U32.numBits, U64.numBits] <;> omega

@[step] theorem ticket_context_spec (eta : Std.Array U8 32#usize) (a : U8) :
    ticket_context eta a ⦃ m => bytes m = JAM.ticketContext (alist eta) a.val ∧ m.val.length = 48 ⦄ := by
  unfold ticket_context
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with concat_spec s s1 (by rw [hs, hs1]; simp; scalar_tac) as ⟨m, hm⟩
  step with alloc.vec.Vec.push_spec m a (by rw [hm, hs, hs1]; simp; scalar_tac) as ⟨m1, hm1⟩
  refine ⟨?_, by rw [hm1, hm, hs, hs1]; simp⟩
  rw [bytes_def, hm1, hm, hs, hs1, ticketContext_eq, ← X_TICKET_bytes, alist_val]
  simp

@[step] theorem hash2_spec {H : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (a b : Std.Array U8 32#usize) :
    hash2 hinst a b ⦃ r => alist r = JAM.blake (alist a ++ alist b) ⦄ := by
  unfold hash2
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step with concat_spec s s1 (by rw [hs, hs1]; simp; scalar_tac) as ⟨m, hm⟩
  obtain ⟨r, hr, hrv⟩ := hH (alloc.vec.Vec.deref m)
  simp only [hr, WP.spec_ok]
  rw [blake_eq, alist_val, show r.val.map (fun b => UInt8.ofNat b.val) = (byteArr r.val).toList by
    simp [byteArr], hrv]
  congr 2
  rw [byteArr, deref_val, hm, hs, hs1]
  simp [alist_val]

/-! ## Order and membership -/

theorem beq_symm (x y : List UInt8) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

theorem tlt_ticket (a b : jam_codec.Ticket) : tlt (ticket a) (ticket b) = JAM.octetLt (alist a.id) (alist b.id) := rfl

theorem strictly_ordered_loop_spec (ts : Slice jam_codec.Ticket) (i : Usize) (h1 : 1 ≤ i.val)
    (hi : i.val ≤ ts.val.length + 1) :
    strictly_ordered_loop ts i ⦃ r => r = JAM.strictlyOrdered ((ts.val.drop (i.val - 1)).map ticket) ⦄ := by
  unfold strictly_ordered_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨i2, hi2⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have hd : (ts.val.drop (i.val - 1)).map ticket = ticket a :: (ts.val.drop i.val).map ticket := by
      rw [List.drop_eq_getElem_cons (i := i.val - 1) (by scalar_tac), List.map_cons,
        show i.val - 1 + 1 = i.val by scalar_tac]
      simp [ha, hi2]
    have hd2 : (ts.val.drop i.val).map ticket = ticket b :: (ts.val.drop (i.val + 1)).map ticket := by
      rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), List.map_cons, ← hb]
    rw [hd, hd2, strictlyOrdered_cons_cons, ← hd2, tlt_ticket, ← hc]
    split
    · rename_i hc1
      step as ⟨i3, hi3⟩
      step with strictly_ordered_loop_spec ts i3 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi3, hc1]; simp
    · rename_i hc1
      simp only [WP.spec_ok]
      have : c = false := by simpa using hc1
      rw [this]; rfl
  · simp only [WP.spec_ok]
    have hl : (ts.val.drop (i.val - 1)).length ≤ 1 := by simp; scalar_tac
    generalize (ts.val.drop (i.val - 1)) = l at hl
    match l, hl with
    | [], _ => rfl
    | [_], _ => rfl
termination_by ts.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem strictly_ordered_spec (ts : Slice jam_codec.Ticket) :
    strictly_ordered ts ⦃ r => r = JAM.strictlyOrdered (ts.val.map ticket) ⦄ := by
  unfold strictly_ordered
  step with strictly_ordered_loop_spec ts 1#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem has_id_loop_spec (ts : Slice jam_codec.Ticket) (id : Std.Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ ts.val.length) :
    has_id_loop ts id i ⦃ r => r = ((ts.val.drop i.val).map ticket).any (fun b => alist id == b.id.toList) ⦄ := by
  unfold has_id_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), List.map_cons, List.any_cons, ← ht]
    have hb' : b = (alist id == (ticket t).id.toList) := by rw [hb, beq_symm]; rfl
    rw [← hb']
    split
    · rename_i hb1
      simp [hb1]
    · rename_i hb1
      step as ⟨i2, hi2⟩
      step with has_id_loop_spec ts id i2 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi2]; simp [show b = false by simpa using hb1]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by ts.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem has_id_spec (ts : Slice jam_codec.Ticket) (id : Std.Array U8 32#usize) :
    has_id ts id ⦃ r => r = (ts.val.map ticket).any (fun b => alist id == b.id.toList) ⦄ := by
  unfold has_id
  step with has_id_loop_spec ts id 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem any_duplicate_loop_spec (new acc : Slice jam_codec.Ticket) (i : Usize) (hi : i.val ≤ new.val.length) :
    any_duplicate_loop new acc i ⦃ r =>
      r = ((new.val.drop i.val).map ticket).any (fun t => (acc.val.map ticket).any (sameId t)) ⦄ := by
  unfold any_duplicate_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), List.map_cons, List.any_cons, ← ht]
    have hb' : b = (acc.val.map ticket).any (sameId (ticket t)) := by rw [hb]; rfl
    rw [← hb']
    split
    · rename_i hb1
      simp [hb1]
    · rename_i hb1
      step as ⟨i2, hi2⟩
      step with any_duplicate_loop_spec new acc i2 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi2]; simp [show b = false by simpa using hb1]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by new.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem any_duplicate_spec (new acc : Slice jam_codec.Ticket) :
    any_duplicate new acc ⦃ r => r = (new.val.map ticket).any (fun t => (acc.val.map ticket).any (sameId t)) ⦄ := by
  unfold any_duplicate
  step with any_duplicate_loop_spec new acc 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem all_kept_loop_spec (new acc : Slice jam_codec.Ticket) (i : Usize) (hi : i.val ≤ new.val.length) :
    all_kept_loop new acc i ⦃ r =>
      r = ((new.val.drop i.val).map ticket).all (fun t => (acc.val.map ticket).any (sameId t)) ⦄ := by
  unfold all_kept_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), List.map_cons, List.all_cons, ← ht]
    have hb' : b = (acc.val.map ticket).any (sameId (ticket t)) := by rw [hb]; rfl
    rw [← hb']
    split
    · rename_i hb1
      step as ⟨i2, hi2⟩
      step with all_kept_loop_spec new acc i2 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi2]; simp [hb1]
    · rename_i hb1
      simp [show b = false by simpa using hb1]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by new.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem all_kept_spec (new acc : Slice jam_codec.Ticket) :
    all_kept new acc ⦃ r => r = (new.val.map ticket).all (fun t => (acc.val.map ticket).any (sameId t)) ⦄ := by
  unfold all_kept
  step with all_kept_loop_spec new acc 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

/-! ## Capped insertion -/

theorem insert_pos_loop_spec (out : Slice jam_codec.Ticket) (t : jam_codec.Ticket) (j : Usize)
    (hj : j.val ≤ out.val.length) :
    insert_pos_loop out t j ⦃ r => r.val =
      j.val + (((out.val.drop j.val).map ticket).takeWhile (fun b => tlt b (ticket t))).length ⦄ := by
  unfold insert_pos_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := j.val) (by scalar_tac), List.map_cons, List.takeWhile_cons, ← hu,
      tlt_ticket, ← hb]
    split
    · rename_i hb1
      step as ⟨j1, hj1⟩
      step with insert_pos_loop_spec out t j1 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hj1]; simp; omega
    · rename_i hb1
      simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp; scalar_tac
termination_by out.val.length - j.val
decreasing_by scalar_decr_tac

@[step] theorem insert_pos_spec (out : Slice jam_codec.Ticket) (t : jam_codec.Ticket) :
    insert_pos out t ⦃ r => r.val = ((out.val.map ticket).takeWhile (fun b => tlt b (ticket t))).length ⦄ := by
  unfold insert_pos
  step with insert_pos_loop_spec out t 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem take_tickets_loop_spec (ts : Slice jam_codec.Ticket) (n : Usize) (out : alloc.vec.Vec jam_codec.Ticket)
    (i : Usize) (hi : i.val ≤ ts.val.length) (hin : i.val ≤ n.val) (hout : out.val = ts.val.take i.val) :
    take_tickets_loop ts n out i ⦃ r => r.val = ts.val.take n.val ⦄ := by
  unfold take_tickets_loop
  dsimp only
  split
  · rename_i hlt
    split
    · rename_i hn
      step as ⟨t, ht⟩
      step as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      apply take_tickets_loop_spec ts n out1 i2 (by scalar_tac) (by scalar_tac)
      rw [hout1, hout, hi2, ht, List.take_succ_eq_append_getElem (by scalar_tac)]
    · simp only [WP.spec_ok]
      rw [hout, show i.val = n.val by scalar_tac]
  · simp only [WP.spec_ok]
    rw [hout, List.take_of_length_le (by scalar_tac), List.take_of_length_le (by scalar_tac)]
termination_by ts.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem take_tickets_spec (ts : Slice jam_codec.Ticket) (n : Usize) :
    take_tickets ts n ⦃ r => r.val = ts.val.take n.val ⦄ := by
  unfold take_tickets
  step with take_tickets_loop_spec ts n (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) as ⟨r, hr⟩
  exact hr

theorem insertIdx_eq_take_drop {α : Type} (l : List α) (x : α) (i : Nat) (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil => simp at h; subst h; simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ k => simp [List.insertIdx_succ_cons, ih k (by simp at h; omega)]

theorem ins_eq_take_drop (a : JAM.Ticket) (l : List JAM.Ticket) :
    ins a l = l.take (l.takeWhile (fun b => tlt b a)).length ++ a ::
      l.drop (l.takeWhile (fun b => tlt b a)).length := by
  unfold ins
  have hl := List.takeWhile_append_dropWhile (p := fun b => tlt b a) (l := l)
  generalize l.takeWhile (fun b => tlt b a) = A at hl ⊢
  generalize l.dropWhile (fun b => tlt b a) = B at hl ⊢
  rw [← hl, List.take_left, List.drop_left]

theorem capped_eq {α : Type} (L : List α) (T : α) (p cap : Nat) (hp : p ≤ L.length) (hpc : p < cap)
    (hL : L.length ≤ cap) :
    (if L.length ≥ cap then L.take (cap - 1) else L).take p ++
        T :: (if L.length ≥ cap then L.take (cap - 1) else L).drop p =
      (L.take p ++ T :: L.drop p).take cap := by
  rw [List.take_append, List.length_take, Nat.min_eq_left hp,
    List.take_of_length_le (l := L.take p) (by simp; omega)]
  have hc : cap - p = (cap - p - 1) + 1 := by omega
  rw [hc, List.take_succ_cons]
  by_cases h : L.length ≥ cap
  · simp only [h, ↓reduceIte, List.take_take, Nat.min_eq_left (show p ≤ cap - 1 by omega), List.drop_take,
      show cap - 1 - p = cap - p - 1 by omega]
  · simp only [h, ↓reduceIte]
    rw [List.take_of_length_le (l := L.drop p) (by simp; omega)]

theorem length_takeWhile_le {α : Type} (p : α → Bool) (l : List α) : (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_sublist p).length_le

theorem insert_capped_raw (out : alloc.vec.Vec jam_codec.Ticket) (t : jam_codec.Ticket) (cap : Usize)
    (hcap : out.val.length ≤ cap.val) :
    insert_capped out t cap ⦃ r =>
      ∃ p, p ≤ out.val.length ∧ p = ((out.val.map ticket).takeWhile (fun b => tlt b (ticket t))).length ∧
        r.val = (out.val.take p ++ t :: out.val.drop p).take cap.val ⦄ := by
  unfold insert_capped
  dsimp only
  step as ⟨p, hp⟩
  have hp' : p.val = ((out.val.map ticket).takeWhile (fun b => tlt b (ticket t))).length := by
    rw [hp, deref_val]
  have hple : p.val ≤ out.val.length := by
    have := length_takeWhile_le (fun b => tlt b (ticket t)) (out.val.map ticket); simp at this; omega
  split
  · rename_i hpc
    simp only [WP.spec_ok]
    refine ⟨p.val, hple, hp', ?_⟩
    have h1 : p.val = out.val.length := by scalar_tac
    rw [h1, List.take_length, List.drop_length, List.take_append, List.take_of_length_le (by omega)]
    rw [show cap.val - out.val.length = 0 by scalar_tac, List.take_zero, List.append_nil]
  · rename_i hpc
    have hpc' : p.val < cap.val := by scalar_tac
    have key := capped_eq out.val t p.val cap.val hple hpc' hcap
    -- the truncated vector
    have hstep : ∀ o : alloc.vec.Vec jam_codec.Ticket,
        o.val = (if out.val.length ≥ cap.val then out.val.take (cap.val - 1) else out.val) →
        (if p = alloc.vec.Vec.len o then alloc.vec.Vec.push o t else alloc.vec.Vec.insert o p t) ⦃ r =>
          ∃ p', p' ≤ out.val.length ∧ p' = ((out.val.map ticket).takeWhile (fun b => tlt b (ticket t))).length ∧
            r.val = (out.val.take p' ++ t :: out.val.drop p').take cap.val ⦄ := by
      intro o hov
      have hol : o.val.length < cap.val := by
        by_cases h : out.val.length ≥ cap.val
        · simp only [hov, h, ↓reduceIte, List.length_take]; omega
        · simp only [hov, h, ↓reduceIte]; omega
      have hpo : p.val ≤ o.val.length := by
        by_cases h : out.val.length ≥ cap.val
        · simp only [hov, h, ↓reduceIte, List.length_take]; omega
        · simp only [hov, h, ↓reduceIte]; exact hple
      split
      · rename_i heq
        have he : p.val = o.val.length := by simpa using congrArg UScalar.val heq
        step with alloc.vec.Vec.push_spec o t (by scalar_tac) as ⟨o1, ho1⟩
        refine ⟨p.val, hple, hp', ?_⟩
        rw [ho1, ← key, ← hov, he, List.take_length, List.drop_length]
      · rename_i hne
        have hlt : p.val < o.val.length := by
          have : p.val ≠ o.val.length := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
          omega
        step with alloc.vec.Vec.insert_spec o p t (by simpa using hlt) (by scalar_tac) as ⟨o1, ho1⟩
        refine ⟨p.val, hple, hp', ?_⟩
        rw [ho1, ← key, ← hov, insertIdx_eq_take_drop _ _ _ hpo]
    split
    · rename_i hge
      step as ⟨c1, hc1⟩
      step with take_tickets_spec (alloc.vec.Vec.deref out) c1 as ⟨o, ho⟩
      apply hstep o
      rw [ho, deref_val, hc1]
      have : out.val.length ≥ cap.val := by scalar_tac
      simp [this]
    · rename_i hlt
      simp only [bind_ok]
      apply hstep out
      have : ¬ out.val.length ≥ cap.val := by scalar_tac
      simp [this]

@[step] theorem insert_capped_spec (out : alloc.vec.Vec jam_codec.Ticket) (t : jam_codec.Ticket) (cap : Usize)
    (hcap : out.val.length ≤ cap.val) :
    insert_capped out t cap ⦃ r =>
      r.val.map ticket = (ins (ticket t) (out.val.map ticket)).take cap.val ∧ r.val.length ≤ cap.val ⦄ := by
  apply WP.spec_mono (insert_capped_raw out t cap hcap)
  rintro r ⟨p, hple, hp, hr⟩
  refine ⟨?_, by rw [hr]; simp⟩
  rw [hr, ins_eq_take_drop, ← hp, List.map_take, List.map_append, List.map_take, List.map_cons, List.map_drop]

/-- One insertion step keeps "the first `cap` of the sorted suffix". -/
theorem step_sorted (T : JAM.Ticket) (rest : List JAM.Ticket) (cap : Nat) (out : List JAM.Ticket)
    (h : out = (rest.mergeSort tle).take cap) :
    (ins T out).take cap = ((T :: rest).mergeSort tle).take cap := by
  rw [h, take_ins_take, mergeSort_cons_ins]

theorem accumulate_loop0_spec (base : Slice jam_codec.Ticket) (cap : Usize)
    (out : alloc.vec.Vec jam_codec.Ticket) (i : Usize) (hi : i.val ≤ base.val.length)
    (hout : out.val.map ticket = (((base.val.drop i.val).map ticket).mergeSort tle).take cap.val)
    (hlen : out.val.length ≤ cap.val) :
    accumulate_loop0 base cap out i ⦃ r =>
      r.val.map ticket = ((base.val.map ticket).mergeSort tle).take cap.val ∧ r.val.length ≤ cap.val ⦄ := by
  unfold accumulate_loop0
  split
  · rename_i hpos
    step as ⟨i1, hi1⟩
    step as ⟨t, ht⟩
    step with insert_capped_spec out t cap hlen as ⟨o, ho, hol⟩
    apply accumulate_loop0_spec base cap o i1 (by scalar_tac) _ hol
    rw [ho, step_sorted _ _ _ _ hout, ← List.map_cons, ht,
      List.drop_eq_getElem_cons (l := base.val) (i := i1.val) (by scalar_tac),
      show i1.val + 1 = i.val by scalar_tac]
  · simp only [WP.spec_ok]
    have : i.val = 0 := by scalar_tac
    rw [this, List.drop_zero] at hout
    exact ⟨hout, hlen⟩
termination_by i.val
decreasing_by scalar_decr_tac

theorem accumulate_loop1_spec (new base : Slice jam_codec.Ticket) (cap : Usize)
    (out : alloc.vec.Vec jam_codec.Ticket) (j : Usize) (hj : j.val ≤ new.val.length)
    (hout : out.val.map ticket = ((((new.val.drop j.val) ++ base.val).map ticket).mergeSort tle).take cap.val)
    (hlen : out.val.length ≤ cap.val) :
    accumulate_loop1 new cap out j ⦃ r =>
      r.val.map ticket = (((new.val ++ base.val).map ticket).mergeSort tle).take cap.val ⦄ := by
  unfold accumulate_loop1
  split
  · rename_i hpos
    step as ⟨j1, hj1⟩
    step as ⟨t, ht⟩
    step with insert_capped_spec out t cap hlen as ⟨o, ho, hol⟩
    apply accumulate_loop1_spec new base cap o j1 (by scalar_tac) _ hol
    rw [ho, step_sorted _ _ _ _ hout, ← List.map_cons, ht, ← List.cons_append,
      List.drop_eq_getElem_cons (l := new.val) (i := j1.val) (by scalar_tac),
      show j1.val + 1 = j.val by scalar_tac]
  · simp only [WP.spec_ok]
    have : j.val = 0 := by scalar_tac
    rw [this, List.drop_zero] at hout
    exact hout
termination_by j.val
decreasing_by scalar_decr_tac

/-- $\gamma'_A$: the first `cap` of `new ++ base` sorted stably by identifier. -/
@[step] theorem accumulate_spec (new base : Slice jam_codec.Ticket) (cap : Usize) :
    accumulate new base cap ⦃ r =>
      r.val.map ticket = (((new.val ++ base.val).map ticket).mergeSort tle).take cap.val ⦄ := by
  unfold accumulate
  step with accumulate_loop0_spec base cap (alloc.vec.Vec.new _) base.len (by simp)
    (by simp) (by simp) as ⟨o, ho, hol⟩
  step with accumulate_loop1_spec new base cap o new.len (by simp)
    (by rw [ho]; simp) hol as ⟨r, hr⟩
  exact hr

end Refines.JamSafrole
