import Refines.JamSafrole.Tickets

/-! # Safrole (`crates/jam-safrole`): the sequencer, the fallback keys and the extrinsic checks -/

open Aeneas Aeneas.Std Result

namespace Refines.JamSafrole

/-- A 32-octet array (`#usize` literals in binder types confuse the parser). -/
abbrev H32 := Std.Array U8 32#usize

open jam_safrole Bridge Spec.Safrole

/-- jam-lean's outside-in step, on the bridged tickets. -/
def oiStep (s : List JAM.Ticket) (i : Nat) : Option JAM.Ticket :=
  if i % 2 = 0 then s[i / 2]? else s[s.length - 1 - i / 2]?

theorem outside_in_loop_spec (s : Slice jam_codec.Ticket) (out : alloc.vec.Vec jam_codec.Ticket) (i : Usize)
    (hi : i.val ≤ s.val.length) (hout : out.val.map ticket = (List.range i.val).filterMap (oiStep (s.val.map ticket)))
    (hlen : out.val.length = i.val) :
    outside_in_loop s out i ⦃ r => r.val.map ticket = JAM.outsideIn (s.val.map ticket) ∧ r.val.length = s.val.length ⦄ := by
  unfold outside_in_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨i2, hi2⟩
    have hstep : ∀ t : jam_codec.Ticket, oiStep (s.val.map ticket) i.val = some (ticket t) →
        ∀ out1 : alloc.vec.Vec jam_codec.Ticket, out1.val = out.val ++ [t] →
        out1.val.map ticket = (List.range (i.val + 1)).filterMap (oiStep (s.val.map ticket)) := by
      intro t ht out1 ho
      rw [ho, List.range_succ, List.filterMap_append, List.map_append, hout]
      simp [ht]
    split
    · rename_i heven
      step as ⟨i3, hi3⟩
      step as ⟨t, ht⟩
      step as ⟨out1, hout1⟩
      step as ⟨i4, hi4⟩
      have he : i.val % 2 = 0 := by
        have : i2.val = 0 := by simp [heven]
        omega
      apply outside_in_loop_spec s out1 i4 (by scalar_tac) _ (by simp [hout1, hlen, hi4])
      rw [hi4]
      apply hstep t _ out1 hout1
      have hl : i.val / 2 < s.val.length := by scalar_tac
      simp [oiStep, he, ht, hi3, hl]
    · rename_i hodd
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i6, hi6⟩
      step as ⟨t, ht⟩
      step as ⟨out1, hout1⟩
      step as ⟨i7, hi7⟩
      have ho : i.val % 2 ≠ 0 := by
        have : i2.val ≠ 0 := fun e => hodd (UScalar.eq_of_val_eq (by simpa using e))
        omega
      apply outside_in_loop_spec s out1 i7 (by scalar_tac) _ (by simp [hout1, hlen, hi7])
      rw [hi7]
      apply hstep t _ out1 hout1
      have hix : i6.val = s.val.length - 1 - i.val / 2 := by scalar_tac
      simp [oiStep, ho, ht, ← hix, show i6.val < s.val.length by scalar_tac]
  · simp only [WP.spec_ok]
    have : i.val = s.val.length := by scalar_tac
    refine ⟨?_, by rw [hlen, this]⟩
    rw [hout, outsideIn_eq_filterMap, this, List.length_map]
    congr 1; funext j; simp only [oiStep, List.length_map]
termination_by s.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem outside_in_spec (s : Slice jam_codec.Ticket) :
    outside_in s ⦃ r => r.val.map ticket = JAM.outsideIn (s.val.map ticket) ∧ r.val.length = s.val.length ⦄ := by
  unfold outside_in
  step with outside_in_loop_spec s (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) as ⟨r, hr, hl⟩
  exact ⟨hr, hl⟩

/-! ## The fallback key sequence -/

/-- One entry of $F(r, \mathbf{k})$, jam-lean's. -/
def fbEntry (r : List UInt8) (k : List JAM.ValidatorKey) (n : Nat) : List UInt8 :=
  JAM.ValidatorKey.bs (k.getD (PVM.Num.decodeLE ((JAM.blake (r ++ PVM.Num.encodeLE 4 n)).take 4) % k.length)
    JAM.ValidatorKey.null)

theorem four_of_length {α : Type} (l : List α) (h : 4 ≤ l.length) :
    ∃ b0 b1 b2 b3 rest, l = b0 :: b1 :: b2 :: b3 :: rest := by
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: rest, _ => exact ⟨b0, b1, b2, b3, rest, rfl⟩

theorem toNat_ofNat_u8 (x : U8) : (UInt8.ofNat x.val).toNat = x.val :=
  UInt8.toNat_ofNat_of_lt' (show x.val < 256 by scalar_tac)

set_option maxHeartbeats 1000000 in
/-- The fallback-key loop body: the hashed index and the key it picks. -/
theorem fallback_keys_loop_spec {H : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (E : U32) (r : Std.Array U8 32#usize) (k : Slice (Std.Array U8 336#usize))
    (out : alloc.vec.Vec (Std.Array U8 32#usize)) (i : U32) (hi : i.val ≤ E.val)
    (hout : out.val.map alist = (List.range i.val).map (fbEntry (alist r) (k.val.map alist)))
    (hlen : out.val.length = i.val) :
    fallback_keys_loop hinst E r k out i ⦃ x =>
      x.val.map alist = (List.range E.val).map (fbEntry (alist r) (k.val.map alist)) ⦄ := by
  unfold fallback_keys_loop
  split
  · rename_i hlt
    have hiE : i.val + 1 ≤ U32.max := by scalar_tac
    step as ⟨s, hs⟩
    step as ⟨m, hm⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with alloc.vec.Vec.push_spec m i2 (by rw [hm]; simp [hs]; scalar_tac) as ⟨m1, hm1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step with alloc.vec.Vec.push_spec m1 i5 (by rw [hm1, hm]; simp [hs]; scalar_tac) as ⟨m2, hm2⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step with alloc.vec.Vec.push_spec m2 i8 (by rw [hm2, hm1, hm]; simp [hs]; scalar_tac) as ⟨m3, hm3⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step with alloc.vec.Vec.push_spec m3 i10 (by rw [hm3, hm2, hm1, hm]; simp [hs]; scalar_tac) as ⟨m4, hm4⟩
    have hmsg : byteArr (alloc.vec.Vec.deref m4).val = ⟨(alist r ++ PVM.Num.encodeLE 4 i.val).toArray⟩ := by
      rw [byteArr, deref_val, hm4, hm3, hm2, hm1, hm, hs, encodeLE_four, alist_val]
      have e2 : i2.val = i.val % 256 := by rw [hi2, UScalar.cast_val_eq, hi1]; simp
      have e5 : i5.val = i.val / 256 % 256 := by rw [hi5, UScalar.cast_val_eq, hi4, hi3]; simp
      have e8 : i8.val = i.val / 256 / 256 % 256 := by rw [hi8, UScalar.cast_val_eq, hi7, hi6]; simp; omega
      have e10 : i10.val = i.val / 256 / 256 / 256 % 256 := by rw [hi10, UScalar.cast_val_eq, hi9]; simp; omega
      simp [e2, e5, e8, e10]
    obtain ⟨h, hh, hhv⟩ := hH (alloc.vec.Vec.deref m4)
    simp only [hh, bind_ok]
    obtain ⟨b0, b1, b2, b3, rest, hl⟩ := four_of_length h.val (by simp)
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    have h12 : i12.val < 256 := by rw [hi12]; simp; scalar_tac
    step as ⟨i13, hi13⟩
    step as ⟨i14, hi14⟩
    have h14 : i14.val < 256 := by rw [hi14]; simp; scalar_tac
    step as ⟨i15, hi15⟩
    step as ⟨i16, hi16⟩
    step as ⟨i17, hi17⟩
    step as ⟨i18, hi18⟩
    have h18 : i18.val < 256 := by rw [hi18]; simp; scalar_tac
    step as ⟨i19, hi19⟩
    step as ⟨i20, hi20⟩
    step as ⟨i21, hi21⟩
    step as ⟨i22, hi22⟩
    have h22 : i22.val < 256 := by rw [hi22]; simp; scalar_tac
    step as ⟨i23, hi23⟩
    step as ⟨jj, hjj⟩
    have hb0 : i11 = b0 := by rw [hi11]; simp [hl]
    have hb1 : i13 = b1 := by rw [hi13]; simp [hl]
    have hb2 : i17 = b2 := by rw [hi17]; simp [hl]
    have hb3 : i21 = b3 := by rw [hi21]; simp [hl]
    -- the index jam-lean decodes
    have hdec : PVM.Num.decodeLE ((JAM.blake (alist r ++ PVM.Num.encodeLE 4 i.val)).take 4) = jj.val := by
      rw [blake_eq, ← hmsg, ← hhv, show (byteArr h.val).toList = h.val.map (fun b => UInt8.ofNat b.val) by
        simp [byteArr], hl, List.map_cons, List.map_cons, List.map_cons, List.map_cons, decodeLE_four,
        toNat_ofNat_u8, toNat_ofNat_u8, toNat_ofNat_u8, toNat_ofNat_u8]
      have := hjj; rw [hi23, hi20, hi19, hi16, hi15, hi12, hi14, hi18, hi22] at this
      simp only [UScalar.cast_val_eq] at this
      rw [hb0, hb1, hb2, hb3] at this
      have : b0.val < 256 := by scalar_tac
      have : b1.val < 256 := by scalar_tac
      have : b2.val < 256 := by scalar_tac
      have : b3.val < 256 := by scalar_tac
      simp only [UScalarTy.numBits] at *
      omega
    have hentry : ∀ a1 : H32, alist a1 = fbEntry (alist r) (k.val.map alist) i.val →
        ∀ out1 : alloc.vec.Vec H32, out1.val = out.val ++ [a1] →
        ∀ i24 : U32, i24.val = i.val + 1 →
        fallback_keys_loop hinst E r k out1 i24 ⦃ x =>
          x.val.map alist = (List.range E.val).map (fbEntry (alist r) (k.val.map alist)) ⦄ := by
      intro a1 ha1 out1 hout1 i24 hi24
      apply fallback_keys_loop_spec hinst hH E r k out1 i24 (by scalar_tac) _ (by simp [hout1, hlen, hi24])
      rw [hout1, hi24, List.range_succ, List.map_append, List.map_append, hout]; simp [ha1]
    step as ⟨b, hb⟩
    split
    · rename_i hbt
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step with alloc.vec.Vec.push_spec out a1 (by scalar_tac) as ⟨out1, hout1⟩
      step as ⟨i24, hi24⟩
      apply hentry a1 _ out1 hout1 i24 hi24
      have hk : k.val = [] := by
        have : b = true := hbt
        rw [hb] at this; simpa [core.slice.Slice.is_empty, Slice.len] using this
      rw [ha1, ha, fbEntry, hk]; simp
    · rename_i hbf
      step as ⟨i24, hi24'⟩
      step as ⟨i26, hi26⟩
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step with alloc.vec.Vec.push_spec out a1 (by scalar_tac) as ⟨out1, hout1⟩
      step as ⟨i27, hi27⟩
      apply hentry a1 _ out1 hout1 i27 hi27
      have hkne : k.val.length ≠ 0 := by
        intro e
        have : b = true := by rw [hb]; simp [e]
        exact hbf this
      rw [ha1, ha, fbEntry, hdec]
      have hidx : i26.val = jj.val % k.val.length := by
        rw [hi26, hi24']; simp
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hkne))]
      simp [hidx]
  · simp only [WP.spec_ok]
    rw [hout, show i.val = E.val by scalar_tac]
termination_by E.val - i.val
decreasing_by scalar_decr_tac

/-- $F(r, \kappa')$. -/
@[step] theorem fallback_keys_spec {H : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (params : JAM.Params) (E : U32) (hE : params.epochLen = E.val) (r : Std.Array U8 32#usize)
    (k : Slice (Std.Array U8 336#usize)) :
    fallback_keys hinst E r k ⦃ x => x.val.map alist = JAM.fallbackKeys params (alist r) (k.val.map alist) ⦄ := by
  unfold fallback_keys
  step with fallback_keys_loop_spec hinst hH E r k (alloc.vec.Vec.new _) 0#u32 (by simp) (by simp) (by simp)
    as ⟨x, hx⟩
  rw [hx, fallbackKeys_eq, hE]; rfl

/-! ## The tickets extrinsic -/

@[step] theorem max_attempts_spec (params : JAM.Params) (E : U32) (hE : params.epochLen = E.val)
    (p : List JAM.ValidatorKey) (n : Usize) (hn : p.length = n.val) :
    max_attempts E n ⦃ r => r.val = JAM.maxAttempts params p ⦄ := by
  unfold max_attempts
  rw [maxAttempts_eq, hE, hn]
  split
  · rename_i h0; simp only [WP.spec_ok]; simp [show n.val = 0 by scalar_tac]
  · rename_i h0
    split
    · rename_i hE0; simp only [WP.spec_ok]; simp [show E.val = 0 by scalar_tac]
    · rename_i hE0
      have hn0 : n.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      have hE0' : E.val ≠ 0 := fun e => hE0 (UScalar.eq_of_val_eq (by simpa using e))
      simp only [hn0, hE0', or_self, ↓reduceIte]
      step as ⟨a, ha⟩
      have haE : a.val = E.val := by
        rw [ha, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; scalar_tac
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨d, hd⟩
      have hdn : d.val = n.val := by
        rw [hd, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have h := n.hBounds
        rcases System.Platform.numBits_eq with h' | h' <;>
          simp only [UScalarTy.numBits, h'] at h <;> simp <;> omega
      step as ⟨e, he⟩
      have hec : e.val ≤ c.val := by rw [he]; exact Nat.div_le_self _ _
      step as ⟨f, hf⟩
      rw [hf, he, hdn, hc, hb, haE]

theorem bad_attempt_loop_spec (ts : Slice jam_codec.TicketProof) (n : U64) (i : Usize) (hi : i.val ≤ ts.val.length) :
    bad_attempt_loop ts n i ⦃ r => r = ((ts.val.drop i.val).map ticketProof).any (fun t => decide (t.attempt ≥ n.val)) ⦄ := by
  unfold bad_attempt_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨tp, htp⟩
    step as ⟨a, ha⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), List.map_cons, List.any_cons, ← htp]
    have hav : a.val = tp.attempt.val := by rw [ha]; simp
    split
    · rename_i hge
      simp only [WP.spec_ok]
      have : (ticketProof tp).attempt ≥ n.val := by simp [ticketProof]; scalar_tac
      simp [this]
    · rename_i hge
      step as ⟨i3, hi3⟩
      step with bad_attempt_loop_spec ts n i3 (by scalar_tac) as ⟨r, hr⟩
      have : ¬ (ticketProof tp).attempt ≥ n.val := by simp [ticketProof]; scalar_tac
      rw [hr, hi3]; simp [this]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by ts.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem bad_attempt_spec (ts : Slice jam_codec.TicketProof) (n : U64) :
    bad_attempt ts n ⦃ r => r = (ts.val.map ticketProof).any (fun t => decide (t.attempt ≥ n.val)) ⦄ := by
  unfold bad_attempt
  step with bad_attempt_loop_spec ts n 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem sbytes_empty : sbytes (Std.Array.to_slice (Std.Array.empty U8)) = [] := by
  simp [sbytes, Std.Array.to_slice, Std.Array.empty]

theorem sbytes_to_slice {n : Usize} (a : Std.Array U8 n) : sbytes (Std.Array.to_slice a) = alist a := by
  simp [sbytes, alist_val, Std.Array.to_slice]

theorem bad_proof_loop_spec {R : Type} (rinst : BsRing R) (ring : R) (c : JAM.Crypto) (hR : BsRingRefines rinst ring c)
    (ts : Slice jam_codec.TicketProof) (root : Slice U8) (eta2 : Std.Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ ts.val.length) :
    bad_proof_loop rinst ring ts root eta2 i ⦃ r => r = ((ts.val.drop i.val).map ticketProof).any (fun t =>
      !c.bsRingVerify (sbytes root) (JAM.ticketContext (alist eta2) t.attempt) [] t.proof.toList) ⦄ := by
  unfold bad_proof_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨tp, htp⟩
    step as ⟨v, hv, hvl⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step with hR.2.1 root (alloc.vec.Vec.deref v) s1 s2 (by rw [deref_val, hvl]; exact fits300 (by decide))
      (by rw [hs1]; exact fits300 (by simp)) as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), List.map_cons, List.any_cons, ← htp]
    have hb' : b = c.bsRingVerify (sbytes root) (JAM.ticketContext (alist eta2) (ticketProof tp).attempt) []
        (ticketProof tp).proof.toList := by
      rw [hb, hs1, hs2, sbytes_empty, sbytes_to_slice]
      congr 1
      · simp only [ticketProof]; rw [← hv]; simp [sbytes, bytes, deref_val]
    rw [← hb']
    split
    · rename_i hb1
      step as ⟨i2, hi2⟩
      step with bad_proof_loop_spec rinst ring c hR ts root eta2 i2 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi2]; simp [hb1]
    · rename_i hb1
      simp [show b = false by simpa using hb1]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by ts.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem bad_proof_spec {R : Type} (rinst : BsRing R) (ring : R) (c : JAM.Crypto) (hR : BsRingRefines rinst ring c)
    (ts : Slice jam_codec.TicketProof) (root : Slice U8) (eta2 : Std.Array U8 32#usize) :
    bad_proof rinst ring ts root eta2 ⦃ r => r = (ts.val.map ticketProof).any (fun t =>
      !c.bsRingVerify (sbytes root) (JAM.ticketContext (alist eta2) t.attempt) [] t.proof.toList) ⦄ := by
  unfold bad_proof
  step with bad_proof_loop_spec rinst ring c hR ts root eta2 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem new_tickets_loop_spec {R : Type} (rinst : BsRing R) (ring : R) (c : JAM.Crypto) (hR : BsRingRefines rinst ring c)
    (ts : Slice jam_codec.TicketProof) (out : alloc.vec.Vec jam_codec.Ticket) (i : Usize)
    (hi : i.val ≤ ts.val.length) (hout : out.val.length = i.val) :
    new_tickets_loop rinst ring ts out i ⦃ r => r.val.map ticket = out.val.map ticket ++
      ((ts.val.drop i.val).map ticketProof).map (fun t =>
        ({ id := ⟨(c.bsRingOut t.proof.toList).toArray⟩, attempt := t.attempt } : JAM.Ticket)) ∧
      r.val.length = ts.val.length ⦄ := by
  unfold new_tickets_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨tp, htp⟩
    step as ⟨s, hs⟩
    step with hR.2.2 s as ⟨a, ha⟩
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with new_tickets_loop_spec rinst ring c hR ts out1 i2 (by scalar_tac) (by simp [hout1, hout, hi2]) as ⟨r, hr, hl⟩
    refine ⟨?_, hl⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), ← htp]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    simp only [ticket, ticketProof, ablob_eq, ha, hs, sbytes_to_slice]
    simp [alist]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp; scalar_tac
termination_by ts.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem new_tickets_spec {R : Type} (rinst : BsRing R) (ring : R) (c : JAM.Crypto) (hR : BsRingRefines rinst ring c)
    (ts : Slice jam_codec.TicketProof) :
    new_tickets rinst ring ts ⦃ r => r.val.map ticket = (ts.val.map ticketProof).map (fun t =>
        ({ id := ⟨(c.bsRingOut t.proof.toList).toArray⟩, attempt := t.attempt } : JAM.Ticket)) ∧
      r.val.length = ts.val.length ⦄ := by
  unfold new_tickets
  step with new_tickets_loop_spec rinst ring c hR ts (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr, hl⟩
  exact ⟨by simpa using hr, hl⟩

end Refines.JamSafrole
