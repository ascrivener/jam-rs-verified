import Refines.JamSafrole.Parts
import Refines.JamHash.Blake2b

/-! # Safrole (`crates/jam-safrole`): the transition and the seal check

**`safrole_spec`**: `safrole` returns, without panicking, jam-lean's `JAM.safrole params c` of the
bridged state and input: the same error, or the same posterior state and markers. Hypotheses: the
three parameters agree with `params`, the hash refines Blake2b-256 (`HashRefines`) and the ring
instance refines `c`'s ring primitives (`BsRingRefines`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamSafrole

open jam_safrole Bridge Bridge.JamSafrole Spec.Safrole

@[step] theorem div0_spec (x y : U32) : div0 x y ⦃ r => r.val = x.val / y.val ⦄ := by
  unfold div0
  split
  · rename_i h; simp only [WP.spec_ok]; simp [show y.val = 0 by scalar_tac]
  · step as ⟨r, hr⟩; exact hr

@[step] theorem mod0_spec (x y : U32) : mod0 x y ⦃ r => r.val = x.val % y.val ⦄ := by
  unfold mod0
  split
  · rename_i h; simp only [WP.spec_ok]; simp [show y.val = 0 by scalar_tac]
  · step as ⟨r, hr⟩; exact hr

/-- The chain constants agree. -/
def ParamsAgree (params : JAM.Params) (p : Params) : Prop :=
  params.epochLen = p.epoch_len.val ∧ params.epochTailStart = p.tail_start.val ∧
    params.maxBlockTickets = p.max_block_tickets.val

theorem eta_getD (s : SafroleState) (k : Nat) (hk : k < 4) :
    (state s).eta.getD k [] = alist (s.eta.val[k]'(by simp; omega)) := by
  simp only [state]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem cast_usize_u32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h'] at * <;> omega

theorem cast_u64_u32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; scalar_tac

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a := by simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : ite c a b = b := by simp [h]

/-- **The Safrole transition** (jam-lean `safrole`): under `HashRefines` (Blake2b), `BsRingRefines`
    (the ring VRF instance value) and `ParamsAgree`, the Rust `safrole` returns jam-lean's result through
    `result`. `vinst` needs no hypothesis: `safrole` never calls `bs_verify` or `bs_output`. -/
theorem safrole_spec {H V R : Type} (hinst : jam_hash.Blake2b256 H) (vinst : BsVrf V) (rinst : BsRing R)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (ring : R) (hR : BsRingRefines rinst ring c)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (s : SafroleState) (i : SafroleInput) :
    safrole hinst vinst rinst ring p s i ⦃ r => result r = JAM.safrole params c (state s) (input i) ⦄ := by
  obtain ⟨hE, hY, hK⟩ := hp
  rw [safrole_eq]
  unfold safrole
  have hslot : (input i).slot = i.slot.val := rfl
  have htau : (state s).tau = s.tau.val := rfl
  by_cases h0 : i.slot <= s.tau
  · have hle : (input i).slot ≤ (state s).tau := by rw [hslot, htau]; scalar_tac
    rw [ite_t (hle), ite_t (h0), WP.spec_ok]; rfl
  have hle : ¬ (input i).slot ≤ (state s).tau := by rw [hslot, htau]; scalar_tac
  rw [ite_f (hle), ite_f (h0)]
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  step as ⟨e2, he2⟩
  step as ⟨m2, hm2⟩
  have hc : change params (state s) (input i) ↔ e2.val > e.val := by
    simp only [change, hslot, htau, he, he2, hE]
  -- key rotation
  apply WP.spec_bind (Pₘ := fun t =>
    t.1.val.map alist = pendingP params (state s) (input i) ∧
    t.2.1.val.map alist = activeP params (state s) (input i) ∧
    t.2.2.1.val.map alist = prevP params (state s) (input i) ∧
    bytes t.2.2.2 = ringP params c (state s) (input i))
  · by_cases hch : e2 > e
    · have hcP : change params (state s) (input i) := hc.mpr (by scalar_tac)
      rw [ite_t (hch)]
      step as ⟨pf, hpf⟩
      step as ⟨v, hv⟩
      step with hR.1 (alloc.vec.Vec.deref v) as ⟨root, hroot⟩
      simp only [pendingP, activeP, prevP, ringP, hcP, ↓reduceIte]
      refine ⟨?_, rfl, rfl, ?_⟩
      · rw [hpf, deref_val, deref_val]; rfl
      · rw [hroot, deref_val, hv, deref_val, hpf, deref_val, deref_val]; rfl
    · have hcP : ¬ change params (state s) (input i) := fun h => hch (by have := hc.mp h; scalar_tac)
      rw [ite_f (hch)]
      simp only [WP.spec_ok, pendingP, activeP, prevP, ringP, hcP, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl⟩
  rintro ⟨pending2, active2, prev2, ring_root2⟩ ⟨hP, hA, hPr, hRt⟩
  -- entropy
  step as ⟨a, ha⟩
  step with hash2_spec hinst hH a i.entropy as ⟨eta0, heta0⟩
  apply WP.spec_bind (Pₘ := fun t =>
    alist t.1 = etaP params (state s) (input i) 1 ∧ alist t.2.1 = etaP params (state s) (input i) 2 ∧
    alist t.2.2 = etaP params (state s) (input i) 3)
  · by_cases hch : e2 > e
    · have hcP : change params (state s) (input i) := hc.mpr (by scalar_tac)
      rw [ite_t (hch)]
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      simp only [etaP, hcP, ↓reduceIte, Nat.reduceSub]
      refine ⟨?_, ?_, ?_⟩
      · rw [eta_getD s 0 (by omega), ha]
      · rw [eta_getD s 1 (by omega), ha1]
      · rw [eta_getD s 2 (by omega), ha2]
    · have hcP : ¬ change params (state s) (input i) := fun h => hch (by have := hc.mp h; scalar_tac)
      rw [ite_f (hch)]
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      simp only [etaP, hcP, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [eta_getD s 1 (by omega), ha1]
      · rw [eta_getD s 2 (by omega), ha2]
      · rw [eta_getD s 3 (by omega), ha3]
  rintro ⟨eta1, eta2, eta3⟩ ⟨he1, he2', he3⟩
  -- the ticket-count bound
  have htl : (input i).tickets.length = i.tickets.val.length := by simp [input]
  apply WP.spec_bind (Pₘ := fun l : Usize =>
    l.val = if (input i).slot % params.epochLen < params.epochTailStart then params.maxBlockTickets else 0)
  · by_cases hm : m2 < p.tail_start
    · have : (input i).slot % params.epochLen < params.epochTailStart := by rw [hslot, hE, hY, ← hm2]; scalar_tac
      rw [ite_t hm, WP.spec_ok, ite_t this, cast_usize_u32, hK]
    · have : ¬ (input i).slot % params.epochLen < params.epochTailStart := by rw [hslot, hE, hY, ← hm2]; scalar_tac
      rw [ite_f hm, WP.spec_ok, ite_f this]; rfl
  intro limit hlimit
  by_cases hT : i.tickets.len > limit
  · have : (input i).tickets.length > (if (input i).slot % params.epochLen < params.epochTailStart then
        params.maxBlockTickets else 0) := by rw [htl, ← hlimit]; scalar_tac
    rw [ite_t this, ite_t hT, WP.spec_ok]; rfl
  have : ¬ (input i).tickets.length > (if (input i).slot % params.epochLen < params.epochTailStart then
      params.maxBlockTickets else 0) := by rw [htl, ← hlimit]; scalar_tac
  rw [ite_f this, ite_f hT]
  -- entry indices
  step with max_attempts_spec params p.epoch_len hE (pendingP params (state s) (input i)) pending2.len
    (by rw [← hP]; simp) as ⟨n, hn⟩
  step as ⟨b, hb⟩
  have hb' : b = (input i).tickets.any (fun t => decide (t.attempt ≥ JAM.maxAttempts params (pendingP params (state s) (input i)))) := by
    rw [hb, ← hn, deref_val]; rfl
  by_cases hbt : b = true
  · have hS : ((input i).tickets.any fun t =>
        decide (t.attempt ≥ JAM.maxAttempts params (pendingP params (state s) (input i)))) = true := by
      rw [← hb']; exact hbt
    rw [ite_t hbt, ite_t hS, WP.spec_ok]; rfl
  have hS : ¬ ((input i).tickets.any fun t =>
      decide (t.attempt ≥ JAM.maxAttempts params (pendingP params (state s) (input i)))) = true := by
    rw [← hb']; exact hbt
  rw [ite_f hbt, ite_f hS]
  -- ring proofs
  step with bad_proof_spec rinst ring c hR (alloc.vec.Vec.deref i.tickets) (alloc.vec.Vec.deref ring_root2) eta2 as ⟨b1, hb1⟩
  have hb1' : b1 = (input i).tickets.any (fun t => !c.bsRingVerify (ringP params c (state s) (input i))
      (JAM.ticketContext (etaP params (state s) (input i) 2) t.attempt) [] t.proof.toList) := by
    rw [hb1, ← hRt, ← he2', deref_val]
    simp [sbytes, bytes, deref_val, input]
  by_cases hbt1 : b1 = true
  · have hS1 : ((input i).tickets.any fun t => !c.bsRingVerify (ringP params c (state s) (input i))
        (JAM.ticketContext (etaP params (state s) (input i) 2) t.attempt) [] t.proof.toList) = true := by
      rw [← hb1']; exact hbt1
    rw [ite_t hbt1, ite_t hS1, WP.spec_ok]; rfl
  have hS1 : ¬ ((input i).tickets.any fun t => !c.bsRingVerify (ringP params c (state s) (input i))
      (JAM.ticketContext (etaP params (state s) (input i) 2) t.attempt) [] t.proof.toList) = true := by
    rw [← hb1']; exact hbt1
  rw [ite_f hbt1, ite_f hS1]
  -- the new tickets and their order
  step with new_tickets_spec rinst ring c hR (alloc.vec.Vec.deref i.tickets) as ⟨new, hnew, hnewl⟩
  have hnew' : new.val.map ticket = newT c (input i) := by rw [hnew, deref_val]; rfl
  step as ⟨b2, hb2⟩
  rw [deref_val, hnew'] at hb2
  by_cases hbt2 : b2 = true
  swap
  · have : (!JAM.strictlyOrdered (newT c (input i))) = true := by rw [← hb2]; simpa using hbt2
    rw [ite_t this, ite_f hbt2, WP.spec_ok]; rfl
  have : ¬ (!JAM.strictlyOrdered (newT c (input i))) = true := by rw [← hb2, hbt2]; simp
  rw [ite_f this, ite_t hbt2]
  step as ⟨b3, hb3⟩
  rw [deref_val, deref_val, hnew'] at hb3
  have hacc : (state s).accumulator = s.accumulator.val.map ticket := rfl
  by_cases hbt3 : b3 = true
  · have : ((newT c (input i)).any fun t => (state s).accumulator.any (sameId t)) = true := by
      rw [hacc, ← hb3, hbt3]
    rw [ite_t this, ite_t hbt3, WP.spec_ok]; rfl
  have : ¬ ((newT c (input i)).any fun t => (state s).accumulator.any (sameId t)) = true := by
    rw [hacc, ← hb3]; exact hbt3
  rw [ite_f this, ite_f hbt3]
  -- γ'_A
  apply WP.spec_bind (Pₘ := fun b : Slice jam_codec.Ticket => b.val.map ticket = baseP params (state s) (input i))
  · by_cases hch : e2 > e
    · have hcP : change params (state s) (input i) := hc.mpr (by scalar_tac)
      rw [ite_t hch, WP.spec_ok, deref_val]; simp [baseP, hcP]
    · have hcP : ¬ change params (state s) (input i) := fun h => hch (by have := hc.mp h; scalar_tac)
      rw [ite_f hch, WP.spec_ok, deref_val]; simp only [baseP, hcP, ↓reduceIte]; rfl
  intro base hbase
  step as ⟨i3, hi3⟩
  step as ⟨acc2, hacc2⟩
  have hacc2' : acc2.val.map ticket = accP params c (state s) (input i) := by
    rw [hacc2, deref_val, List.map_append, hnew', hbase, hi3, cast_usize_u32, ← hE]; rfl
  step as ⟨b4, hb4⟩
  rw [deref_val, deref_val, hnew', hacc2'] at hb4
  by_cases hbt4 : b4 = true
  swap
  · have : (!(newT c (input i)).all fun t => (accP params c (state s) (input i)).any (sameId t)) = true := by
      rw [← hb4]; simpa using hbt4
    rw [ite_t this, ite_f hbt4, WP.spec_ok]; rfl
  have : ¬ (!(newT c (input i)).all fun t => (accP params c (state s) (input i)).any (sameId t)) = true := by
    rw [← hb4, hbt4]; simp
  rw [ite_f this, ite_t hbt4]
  -- γ'_S
  have hEi : (input i).slot / params.epochLen = e2.val := by rw [hslot, hE, he2]
  have hEs : (state s).tau / params.epochLen = e.val := by rw [htau, hE, he]
  have hMs : (state s).tau % params.epochLen = m.val := by rw [htau, hE, hm]
  have hMi : (input i).slot % params.epochLen = m2.val := by rw [hslot, hE, hm2]
  have haccl : (state s).accumulator.length = s.accumulator.val.length := by simp [state]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have hi5v : i5.val = p.epoch_len.val := by rw [hi5, cast_usize_u32]
  have hi6v : i6.val = e2.val := by rw [hi6, cast_u64_u32]
  have hi7v : i7.val = e.val := by rw [hi7, cast_u64_u32]
  have hfb : (if e2 = e then ok s.seal_keys else do
        let v ← fallback_keys hinst p.epoch_len eta2 (alloc.vec.Vec.deref active2)
        ok (SealKeys.Keys v)) ⦃ sk => sealKeys sk =
      if (input i).slot / params.epochLen = (state s).tau / params.epochLen then (state s).sealKeys
      else .keys (JAM.fallbackKeys params (etaP params (state s) (input i) 2) (activeP params (state s) (input i))) ⦄ := by
    rw [hEi, hEs]
    by_cases heq : e2 = e
    · rw [ite_t heq, ite_t (by rw [heq]), WP.spec_ok]; rfl
    · rw [ite_f heq, ite_f (fun h => heq (UScalar.eq_of_val_eq h))]
      step with fallback_keys_spec hinst hH params p.epoch_len hE eta2 (alloc.vec.Vec.deref active2) as ⟨v, hv⟩
      simp only [sealKeys]
      rw [hv, deref_val, hA, he2']
  apply WP.spec_bind (Pₘ := fun sk => sealKeys sk = sealP params (state s) (input i))
  · unfold sealP
    by_cases hA6 : i6 = i8
    · have hA' : (input i).slot / params.epochLen = (state s).tau / params.epochLen + 1 := by
        rw [hEi, hEs]; have := congrArg UScalar.val hA6; rw [hi6v, hi8, hi7v] at this; simpa using this
      rw [ite_t hA6]
      by_cases hB : m ≥ p.tail_start
      · have hB' : (state s).tau % params.epochLen ≥ params.epochTailStart := by rw [hMs, hY]; scalar_tac
        rw [ite_t hB]
        by_cases hC : s.accumulator.len = i5
        · have hC' : (state s).accumulator.length = params.epochLen := by
            rw [haccl, hE, ← hi5v]; simpa using congrArg UScalar.val hC
          rw [ite_t hC, ite_t ⟨hA', hB', hC'⟩]
          step as ⟨v, hv, hvl⟩
          simp only [sealKeys]
          rw [hv, deref_val]; rfl
        · have hC' : ¬ (state s).accumulator.length = params.epochLen := by
            rw [haccl, hE, ← hi5v]; intro h; exact hC (UScalar.eq_of_val_eq (by simpa using h))
          have hn : ¬ ((input i).slot / params.epochLen = (state s).tau / params.epochLen + 1 ∧ (state s).tau % params.epochLen ≥ params.epochTailStart ∧ (state s).accumulator.length = params.epochLen) := fun h => hC' h.2.2
          rw [ite_f hC, ite_f hn]
          exact hfb
      · have hB' : ¬ (state s).tau % params.epochLen ≥ params.epochTailStart := by rw [hMs, hY]; scalar_tac
        have hn : ¬ ((input i).slot / params.epochLen = (state s).tau / params.epochLen + 1 ∧ (state s).tau % params.epochLen ≥ params.epochTailStart ∧ (state s).accumulator.length = params.epochLen) := fun h => hB' h.2.1
        rw [ite_f hB, ite_f hn]
        exact hfb
    · have hA' : ¬ (input i).slot / params.epochLen = (state s).tau / params.epochLen + 1 := by
        rw [hEi, hEs]; intro h; apply hA6; apply UScalar.eq_of_val_eq; rw [hi6v, hi8, hi7v]; simpa using h
      have hn : ¬ ((input i).slot / params.epochLen = (state s).tau / params.epochLen + 1 ∧ (state s).tau % params.epochLen ≥ params.epochTailStart ∧ (state s).accumulator.length = params.epochLen) := fun h => hA' h.1
      rw [ite_f hA6, ite_f hn]
      exact hfb
  intro seal_keys2 hsk
  -- H_E
  apply WP.spec_bind (Pₘ := fun em => em.map epochMark = epochMarkP params (state s) (input i))
  · unfold epochMarkP
    by_cases hch : e2 > e
    · have hcP : change params (state s) (input i) := hc.mpr (by scalar_tac)
      rw [ite_t hch, ite_t hcP]
      step as ⟨a1, ha1⟩
      step as ⟨v, hv⟩
      simp only [Option.map_some, epochMark, Option.some.injEq, JAM.EpochMark.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [ablob_eq, eta_getD s 0 (by omega), ha]
      · rw [ablob_eq, eta_getD s 1 (by omega), ha1]
      · rw [hv, deref_val, hP]
    · have hcP : ¬ change params (state s) (input i) := fun h => hch (by have := hc.mp h; scalar_tac)
      rw [ite_f hch, ite_f hcP, WP.spec_ok]; rfl
  intro epoch_mark hem
  -- the posterior state, whatever H_W is
  have hpost : ∀ tm : Option (alloc.vec.Vec jam_codec.Ticket),
      tm.map (fun t => t.val.map ticket) = ticketsMarkP params (state s) (input i) →
      result (core.result.Result.Ok
        ({ tau := i.slot, eta := Std.Array.make 4#usize [eta0, eta1, eta2, eta3] (by simp), prev := prev2,
           active := active2, pending := pending2, staging := s.staging, accumulator := acc2,
           seal_keys := seal_keys2, ring_root := ring_root2 },
         { epoch_mark := epoch_mark, tickets_mark := tm })) =
      Except.ok (postState params c (state s) (input i),
        { epochMark := epochMarkP params (state s) (input i), ticketsMark := ticketsMarkP params (state s) (input i) }) := by
    intro tm htm
    simp only [result, output, Except.ok.injEq, Prod.mk.injEq, JAM.SafroleOutput.mk.injEq]
    refine ⟨?_, hem, htm⟩
    simp only [state, postState]
    congr 1
    show List.map alist [eta0, eta1, eta2, eta3] = _
    simp only [List.map_cons, List.map_nil]
    have h0e : (List.map alist s.eta.val).getD 0 [] = alist a := by rw [ha]; exact eta_getD s 0 (by omega)
    rw [heta0, he1, he2', he3, h0e]
    rfl
  have hnone : ¬ ((input i).slot / params.epochLen = (state s).tau / params.epochLen ∧ (state s).tau % params.epochLen < params.epochTailStart ∧ params.epochTailStart ≤ (input i).slot % params.epochLen ∧ (state s).accumulator.length = params.epochLen) → (ok (core.result.Result.Ok
        ({ tau := i.slot, eta := Std.Array.make 4#usize [eta0, eta1, eta2, eta3] (by simp), prev := prev2,
           active := active2, pending := pending2, staging := s.staging, accumulator := acc2,
           seal_keys := seal_keys2, ring_root := ring_root2 },
         { epoch_mark := epoch_mark, tickets_mark := none })) :
        Result (core.result.Result (SafroleState × SafroleOutput) SafroleError)) ⦃ r =>
      result r = Except.ok (postState params c (state s) (input i),
        { epochMark := epochMarkP params (state s) (input i), ticketsMark := ticketsMarkP params (state s) (input i) }) ⦄ := by
    intro hn
    rw [WP.spec_ok]
    apply hpost
    unfold ticketsMarkP; rw [ite_f hn]; rfl
  by_cases hq : e2 = e
  · rw [ite_t hq]
    have hq' : (input i).slot / params.epochLen = (state s).tau / params.epochLen := by rw [hEi, hEs, hq]
    by_cases hm1 : m < p.tail_start
    · rw [ite_t hm1]
      have hm1' : (state s).tau % params.epochLen < params.epochTailStart := by rw [hMs, hY]; scalar_tac
      by_cases hm3 : p.tail_start ≤ m2
      · rw [ite_t hm3]
        have hm3' : params.epochTailStart ≤ (input i).slot % params.epochLen := by rw [hMi, hY]; scalar_tac
        by_cases hC : s.accumulator.len = i5
        · rw [ite_t hC]
          have hC' : (state s).accumulator.length = params.epochLen := by
            rw [haccl, hE, ← hi5v]; simpa using congrArg UScalar.val hC
          step as ⟨v, hv, hvl⟩
          apply hpost
          have hy : ((input i).slot / params.epochLen = (state s).tau / params.epochLen ∧ (state s).tau % params.epochLen < params.epochTailStart ∧ params.epochTailStart ≤ (input i).slot % params.epochLen ∧ (state s).accumulator.length = params.epochLen) := ⟨hq', hm1', hm3', hC'⟩
          unfold ticketsMarkP; rw [ite_t hy]
          simp only [Option.map_some, hv, deref_val]; rfl
        · rw [ite_f hC]
          apply hnone
          intro h; apply hC; apply UScalar.eq_of_val_eq
          have := h.2.2.2; rw [haccl, hE, ← hi5v] at this; simpa using this
      · rw [ite_f hm3]
        apply hnone
        intro h; apply hm3; have := h.2.2.1; rw [hMi, hY] at this; scalar_tac
    · rw [ite_f hm1]
      apply hnone
      intro h; apply hm1; have := h.2.1; rw [hMs, hY] at this; scalar_tac
  · rw [ite_f hq]
    apply hnone
    intro h; apply hq; apply UScalar.eq_of_val_eq; have := h.1; rw [hEi, hEs] at this; exact this

/-- **The seal and entropy-source conditions** (jam-lean `sealValid`), for every header whose
    timeslot, unsigned encoding, seal and VRF signature are the arguments. -/
theorem seal_valid_spec {V : Type} (vinst : BsVrf V) (c : JAM.Crypto) (hV : BsVrfRefines vinst c)
    (params : JAM.Params) (p : Params) (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys)
    (eta3 author : Std.Array U8 32#usize) (slot : U32) (unsigned : Slice U8)
    (seal_sig vrf_sig : Std.Array U8 96#usize) (h : JAM.Header) (hs : h.slot = slot.val)
    (hu : h.encodeUnsigned = sbytes unsigned) (hss : h.sealSig = ablob seal_sig) (hvs : h.vrfSig = ablob vrf_sig)
    -- `+300`: one uniform margin covering the Thin (156/205) and ring (156/300) verifiers,
    -- chosen for uniformity.
    (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid vinst p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params c (sealKeys sk) (alist eta3) (alist author) h ⦄ := by
  rw [sealValid_eq, hs, hu, hss, hvs]
  have hss' : (ablob seal_sig).toList = sbytes (Std.Array.to_slice seal_sig) := by
    rw [sbytes_to_slice]; rfl
  have hvs' : (ablob vrf_sig).toList = sbytes (Std.Array.to_slice vrf_sig) := by
    rw [sbytes_to_slice]; rfl
  rw [hss', hvs']
  unfold seal_valid sealCheck
  step as ⟨i0, hi0⟩
  step as ⟨idx, hidx⟩
  have hidx' : idx.val = slot.val % params.epochLen := by rw [hidx, cast_usize_u32, hi0, hp]
  -- the entropy-source check, shared
  have tail : ∀ ok' : Bool,
      (if ok' = true then do
          let s ← lift (Std.Array.to_slice author)
          let s1 ← lift (Std.Array.to_slice X_ENTROPY)
          let s2 ← lift (Std.Array.to_slice seal_sig)
          let a ← vinst.bs_output s2
          let s3 ← lift (Std.Array.to_slice a)
          let v ← concat s1 s3
          let s4 := alloc.vec.Vec.deref v
          let s5 ← lift (Std.Array.to_slice (Std.Array.empty U8))
          let s6 ← lift (Std.Array.to_slice vrf_sig)
          vinst.bs_verify s s4 s5 s6
        else ok false) ⦃ b => b = (ok' && c.bsVerify (alist author)
          (JAM.Xentropy ++ c.bsOut (sbytes (Std.Array.to_slice seal_sig))) [] (sbytes (Std.Array.to_slice vrf_sig))) ⦄ := by
    intro ok'
    cases ok'
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      step as ⟨s0, hs0⟩
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      step with hV.2 s2 as ⟨a, ha⟩
      step as ⟨s3, hs3⟩
      step with concat_spec s1 s3 (by rw [hs1, hs3]; simp; scalar_tac) as ⟨v, hv⟩
      step as ⟨s5, hs5⟩
      step as ⟨s6, hs6⟩
      step with hV.1 s0 (alloc.vec.Vec.deref v) s5 s6
        (by rw [deref_val, hv, hs1, hs3]; exact fits300 (by simp)) (by rw [hs5]; exact fits300 (by simp)) as ⟨b, hb⟩
      rw [hb, hs0, hs5, hs6, sbytes_empty, sbytes_to_slice]
      congr 1
      rw [sbytes, deref_val, hv, hs1, hs3, List.map_append, ← sbytes, ← sbytes, sbytes_to_slice,
        sbytes_to_slice, alist_val, X_ENTROPY_bytes, ha, hs2]
  cases sk with
  | Tickets t =>
    simp only [sealKeys]
    apply WP.spec_bind (Pₘ := fun ok' => ok' = (match (t.val.map ticket)[slot.val % params.epochLen]? with
      | some tk => tk.id.toList == c.bsOut (sbytes (Std.Array.to_slice seal_sig)) &&
          c.bsVerify (alist author) (JAM.ticketContext (alist eta3) tk.attempt) (sbytes unsigned)
            (sbytes (Std.Array.to_slice seal_sig))
      | none => false))
    · split
      · rename_i hlt
        have hlt' : slot.val % params.epochLen < t.val.length := by rw [← hidx']; scalar_tac
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt', Option.map_some]
        step as ⟨t1, ht1⟩
        step as ⟨s, hs⟩
        step with hV.2 s as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have ht1' : t1 = t.val[slot.val % params.epochLen] := by rw [ht1]; simp [hidx']
        rw [← ht1']
        have hb' : b = ((ticket t1).id.toList == c.bsOut (sbytes (Std.Array.to_slice seal_sig))) := by
          rw [hb, ha, hs]; rfl
        split
        · rename_i hbt
          step as ⟨s1, hs1⟩
          step as ⟨v, hv, hvl⟩
          step as ⟨s3, hs3⟩
          step with hV.1 s1 (alloc.vec.Vec.deref v) unsigned s3 (by rw [deref_val, hvl]; exact fits300 (by decide)) hlen as ⟨r, hr⟩
          rw [hr, ← hb', hbt, hs1, hs3, sbytes_to_slice]
          simp only [Bool.true_and]
          congr 1
          rw [sbytes, deref_val, ← bytes_def, hv]; rfl
        · rename_i hbf
          simp only [WP.spec_ok]
          rw [← hb', show b = false by simpa using hbf]; rfl
      · rename_i hge
        have hge' : ¬ slot.val % params.epochLen < t.val.length := by rw [← hidx']; scalar_tac
        rw [List.getElem?_eq_none (by simp; omega)]
        simp
    · intro ok' hok
      subst hok
      exact tail _
  | Keys k =>
    simp only [sealKeys]
    apply WP.spec_bind (Pₘ := fun ok' => ok' = ((k.val.map alist).getD (slot.val % params.epochLen) [] == alist author &&
        c.bsVerify (alist author) (JAM.Xfallback ++ alist eta3) (sbytes unsigned) (sbytes (Std.Array.to_slice seal_sig))))
    · split
      · rename_i hlt
        have hlt' : slot.val % params.epochLen < k.val.length := by rw [← hidx']; scalar_tac
        rw [List.getD_eq_getElem _ _ (by simpa using hlt'), List.getElem_map]
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have ha' : a = k.val[slot.val % params.epochLen] := by rw [ha]; simp [hidx']
        rw [← ha']
        split
        · rename_i hbt
          step as ⟨s0, hs0⟩
          step as ⟨s1, hs1⟩
          step as ⟨s2, hs2⟩
          step with concat_spec s1 s2 (by rw [hs1, hs2]; simp; scalar_tac) as ⟨v, hv⟩
          step as ⟨s4, hs4⟩
          step with hV.1 s0 (alloc.vec.Vec.deref v) unsigned s4
            (by rw [deref_val, hv, hs1, hs2]; exact fits300 (by simp)) hlen as ⟨r, hr⟩
          rw [hr, ← hb, hbt, hs0, hs4, sbytes_to_slice]
          simp only [Bool.true_and]
          congr 1
          rw [sbytes, deref_val, hv, hs1, hs2, List.map_append, ← sbytes, ← sbytes, sbytes_to_slice,
            sbytes_to_slice, alist_val, X_FALLBACK_bytes]
        · rename_i hbf
          simp only [WP.spec_ok]
          rw [← hb, show b = false by simpa using hbf]; rfl
      · rename_i hge
        have hge' : ¬ slot.val % params.epochLen < k.val.length := by rw [← hidx']; scalar_tac
        rw [List.getD_eq_default _ _ (by simp; omega), WP.spec_ok]
        have : ([] == alist author) = false := by
          have hl := alist_length author
          cases h : alist author with
          | nil => rw [h] at hl; simp at hl
          | cons _ _ => rfl
        rw [this]; rfl
    · intro ok' hok
      subst hok
      exact tail _

/-- The hypotheses of `safrole_spec` are satisfiable: with jam-hash's proved Blake2b and the
    model ring instance computing `c`'s own primitives, for every crypto parameter `c` of the right
    shape (`BsShape`; `shapeWitness_shape` shows one exists). The model ring instance stands in until
    the proved Rust ring VRF lands; it shows the hypothesis consistent, not the ring correct. -/
theorem safrole_model (c : JAM.Crypto) (hc : BsShape c) (params : JAM.Params) (p : Params)
    (hp : ParamsAgree params p) (s : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (modelVrf c) (modelRing c) () p s i ⦃ r =>
      result r = JAM.safrole params c (state s) (input i) ⦄ :=
  safrole_spec _ _ _ Refines.JamHash.Blake2b.blake2b_hashRefines c () (bsRingRefines_model c hc) params p hp s i

/-- The hypotheses of `seal_valid_spec` are satisfiable: the model VRF instance, for every crypto
    parameter of the right shape. -/
theorem seal_valid_model (c : JAM.Crypto) (hc : BsShape c) (params : JAM.Params) (p : Params)
    (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys) (eta3 author : Std.Array U8 32#usize)
    (slot : U32) (unsigned : Slice U8) (seal_sig vrf_sig : Std.Array U8 96#usize) (h : JAM.Header)
    (hs : h.slot = slot.val) (hu : h.encodeUnsigned = sbytes unsigned) (hss : h.sealSig = ablob seal_sig)
    (hvs : h.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (modelVrf c) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params c (sealKeys sk) (alist eta3) (alist author) h ⦄ :=
  seal_valid_spec _ c (bsVrfRefines_model c hc) params p hp sk eta3 author slot unsigned seal_sig vrf_sig h
    hs hu hss hvs hlen

/-- `safrole_spec` with Blake2b discharged by theorem: at jam-hash's proved `Blake2b`
    (`Refines.JamHash.Blake2b.blake2b_hashRefines`), only the ring hypothesis and `ParamsAgree`
    remain. -/
theorem safrole_blake2b {V R : Type} (vinst : BsVrf V) (rinst : BsRing R) (c : JAM.Crypto) (ring : R)
    (hR : BsRingRefines rinst ring c) (params : JAM.Params) (p : Params) (hp : ParamsAgree params p)
    (s : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 vinst rinst ring p s i ⦃ r =>
      result r = JAM.safrole params c (state s) (input i) ⦄ :=
  safrole_spec _ _ _ Refines.JamHash.Blake2b.blake2b_hashRefines c ring hR params p hp s i

end Refines.JamSafrole
