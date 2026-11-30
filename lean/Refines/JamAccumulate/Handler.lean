import Refines.JamAccumulate.Transfer
import Refines.JamAccumulate.Requests
import Refines.JamAccumulate.Provide
import Bridge.JamAccHandler
import Spec.JamAccumulate.DispatchEq
import Spec.JamAccumulate.Dispatch

/-! # The accumulate host-call handler $F$ (`handler::dispatch`) proved equal to jam-lean's

`dispatch_spec`: on a context meeting the host functions' preconditions (`DPre`), the Rust
`dispatch` returns jam-lean's `AccHost.dispatch` on the bridged environment and context. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

/-- The preconditions the host functions need of the context. `XCap`, and the vector capacities of
    the deferred transfers and provisions, are capacity bounds (README preconditions table). -/
def DPre (e : handler.AccEnv) (c : ctx.AccCtx) : Prop :=
  EnvInv e ∧ CtxInv c ∧ SelfInv c.x ∧ Spec.Acc.BalanceBound (ctxOf c).1.state.accounts ∧ XCap c.x ∧
    c.x.xfers.val.length < Usize.max ∧ c.x.provisions.val.length < Usize.max

/-- A dispatch result agrees with jam-lean's host output. -/
def DAgrees {M : Type} (R : M → PVM.Memory → Prop)
    (r : (jam_pvm.psi_h.HostStatus × U64) × ctx.AccCtx × Std.Array U64 13#usize × M)
    (o : JAM.HostOut JAM.AccCtx) : Prop :=
  hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ ctxOf r.2.1 = o.ctx ∧ regsOf r.2.2.1 = o.regs ∧
    R r.2.2.2 o.mem

@[step] theorem WHAT_spec : host.general.WHAT ⦃ r => r.val = JAM.Result.WHAT ⦄ := by
  unfold host.general.WHAT
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, U64.max, JAM.Result.WHAT]

/-- An unknown host-call id. -/
theorem host_unknown_spec (gas : U64) (regs : Std.Array U64 13#usize) :
    handler.host_unknown gas regs ⦃ r =>
      hostStatusOf r.1.1 = (if gas.val < 1000 then .oog else .cont) ∧
      r.1.2.val = (if gas.val < 1000 then 0 else gas.val - 1000) ∧
      regsOf r.2 = JAM.setR7 (regsOf regs) JAM.Result.WHAT ⦄ := by
  unfold handler.host_unknown
  step*
  · have : gas.val < 1000 := by scalar_tac
    simp_all [hostStatusOf, regsOf_set7]
  · have : ¬ gas.val < 1000 := by scalar_tac
    simp_all [hostStatusOf, regsOf_set7]

/-- `lookup`, `read` or `info` on $x_s = \mathbf{d}[x_s]$, present by `SelfInv`. -/
theorem general_on_self_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (which gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (c : ctx.AccCtx)
    (hc : CtxInv c) (hself : SelfInv c.x) (h64 : 2 ^ 32 < Usize.max) :
    handler.general_on_self hs inst which gas regs m c ⦃ r =>
      Agrees R r ((if which = 3#u64 then JAM.hostLookup else if which = 4#u64 then JAM.hostRead else JAM.hostInfo)
        gas.val (regsOf regs) μ (ctxOf c).1.self (ctxOf c).1.state.accounts ()) ⦄ := by
  unfold handler.general_on_self
  step with WP.spec_and (accounts_get_spec c.x c.x.id hc.1) (sortedMap_get_mem_u32 c.x.state.accounts c.x.id hc.1.1.1.1)
    as ⟨o, ho, hmem⟩
  unfold SelfInv at hself
  cases o with
  | none => rw [← ho] at hself; simp at hself
  | some a =>
    obtain ⟨e0, he0, he0v⟩ := hmem a rfl
    have hai : AcctInv a := he0v ▸ hc.1.1.1.2 e0 he0
    have hselfa : (ctxOf c).1.self = accountOf a := by
      rw [Spec.Acc.self_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
      show ((implicationsOf c.x).state.accounts.get? c.x.id.val).getD default = _
      rw [← ho]; rfl
    have hacc : (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts := rfl
    rw [hselfa, hacc]
    dsimp only
    by_cases h3 : which = 3#u64
    · rw [if_pos h3, if_pos h3]
      exact host_lookup_spec inst R hok gas regs m μ hR a c.x.state.accounts hai hc.1.1.1 h64
    · rw [if_neg h3, if_neg h3]
      by_cases h4 : which = 4#u64
      · rw [if_pos h4, if_pos h4]
        exact host_read_spec hs hH inst R hok gas regs m μ hR a c.x.state.accounts hai hc.1.1.1 h64
      · rw [if_neg h4, if_neg h4]
        exact host_info_spec inst R hok gas regs m μ hR a c.x.state.accounts hc.1.1.1.1

theorem dispatch_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R)
    (e : handler.AccEnv) (c : ctx.AccCtx) (hd : DPre e c) (n gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (h64 : 2 ^ 32 < Usize.max) :
    handler.dispatch hs inst e c n gas regs m ⦃ r =>
      DAgrees R r (JAM.AccHost.dispatch (envOf e) n.val gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.1 ⦄ := by
  obtain ⟨hei, hc, hself, hbal, hcap, hxf, hpv⟩ := hd
  have hpar : (envOf e).params = Bridge.Work.paramsOf e.params := rfl
  have hslot : (envOf e).slot = e.slot.val := rfl
  delta handler.dispatch
  by_cases h0 : n = 0#u64
  · rw [if_pos h0]
    have hn : n.val = 0 := by rw [h0]; rfl
    rw [hn, Spec.Acc.dispatch_0]
    step with host_gas_spec gas regs μ as ⟨p, regs1, h1, h2, h3⟩
    rw [Spec.Acc.hostGas_ctx]
    exact ⟨⟨h1, h2, rfl, h3, by show R m (JAM.hostGas gas.val (regsOf regs) μ ()).mem; rw [Spec.Acc.hostGas_mem]; exact hR⟩, hc⟩
  · rw [if_neg h0]
    by_cases h1 : n = 1#u64
    · rw [if_pos h1]
      have hn : n.val = 1 := by rw [h1]; rfl
      rw [hn, Spec.Acc.dispatch_1]
      step with host_grow_heap_spec inst R hok gas regs m μ hR (alloc.vec.Vec.deref e.code) as ⟨p, regs1, m1, ha⟩
      rw [Spec.Acc.hostGrowHeap_ctx]
      have hcode : byteArray (alloc.vec.Vec.deref e.code) = (envOf e).code := by
        simp [byteArray, envOf, Bridge.vblob, bytes, alloc.vec.Vec.deref]
      rw [hcode] at ha
      exact ⟨⟨ha.1, ha.2.1, rfl, ha.2.2.1, ha.2.2.2⟩, hc⟩
    · rw [if_neg h1]
      by_cases h2 : n = 2#u64
      · rw [if_pos h2]
        have hn : n.val = 2 := by rw [h2]; rfl
        rw [hn, Spec.Acc.dispatch_2]
        step as ⟨s, hs⟩
        have hf : accFetch e.params s (alloc.vec.Vec.deref e.inputs) =
            { params := (envOf e).params, entropy := some (envOf e).entropy, accInputs := some (envOf e).inputs } := by
          simp [accFetch, envOf, sbytes, octets32, hs, alloc.vec.Vec.deref]
        step with host_fetch_spec inst R hok gas regs m μ hR e.params s (alloc.vec.Vec.deref e.inputs) (by simpa [EnvInv, alloc.vec.Vec.deref] using hei) as ⟨p, regs1, m1, ha⟩
        rw [Spec.Acc.hostFetch_ctx]
        rw [hf] at ha
        exact ⟨⟨ha.1, ha.2.1, rfl, ha.2.2.1, ha.2.2.2⟩, hc⟩
      · rw [if_neg h2]
        by_cases h3 : n = 3#u64
        · rw [if_pos h3]
          have hn : n.val = 3 := by rw [h3]; rfl
          rw [hn, Spec.Acc.dispatch_3]
          step with general_on_self_spec hs hH inst R hok n gas regs m μ hR c hc hself h64 as ⟨p, regs1, m1, ha⟩
          simp only [h3, ↓reduceIte] at ha
          rw [Spec.Acc.hostLookup_ctx]
          exact ⟨⟨ha.1, ha.2.1, rfl, ha.2.2.1, ha.2.2.2⟩, hc⟩
        · rw [if_neg h3]
          by_cases h4 : n = 4#u64
          · rw [if_pos h4]
            have hn : n.val = 4 := by rw [h4]; rfl
            rw [hn, Spec.Acc.dispatch_4]
            step with general_on_self_spec hs hH inst R hok n gas regs m μ hR c hc hself h64 as ⟨p, regs1, m1, ha⟩
            simp only [h3, h4, ↓reduceIte] at ha
            rw [Spec.Acc.hostRead_ctx]
            exact ⟨⟨ha.1, ha.2.1, rfl, ha.2.2.1, ha.2.2.2⟩, hc⟩
          · rw [if_neg h4]
            by_cases h6 : n = 6#u64
            · rw [if_pos h6]
              have hn : n.val = 6 := by rw [h6]; rfl
              rw [hn, Spec.Acc.dispatch_6]
              step with general_on_self_spec hs hH inst R hok n gas regs m μ hR c hc hself h64 as ⟨p, regs1, m1, ha⟩
              simp only [h3, h4, ↓reduceIte] at ha
              rw [Spec.Acc.hostInfo_ctx]
              exact ⟨⟨ha.1, ha.2.1, rfl, ha.2.2.1, ha.2.2.2⟩, hc⟩
            · rw [if_neg h6]
              by_cases h5 : n = 5#u64
              · rw [if_pos h5]
                have hn : n.val = 5 := by rw [h5]; rfl
                rw [hn, Spec.Acc.dispatch_5]
                step with host_write_spec hs hH inst R hok gas regs m μ hR c hc hcap h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
              · rw [if_neg h5]
                by_cases h16 : n = 16#u64
                · rw [if_pos h16]
                  have hn : n.val = 16 := by rw [h16]; rfl
                  rw [hn, Spec.Acc.dispatch_16]
                  step with host_bless_spec inst R hok gas regs m μ hR e.params (envOf e) hpar c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                  exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                · rw [if_neg h16]
                  by_cases h17 : n = 17#u64
                  · rw [if_pos h17]
                    have hn : n.val = 17 := by rw [h17]; rfl
                    rw [hn, Spec.Acc.dispatch_17]
                    step with host_assign_spec inst R hok gas regs m μ hR e.params (envOf e) hpar c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                    exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                  · rw [if_neg h17]
                    by_cases h18 : n = 18#u64
                    · rw [if_pos h18]
                      have hn : n.val = 18 := by rw [h18]; rfl
                      rw [hn, Spec.Acc.dispatch_18]
                      step with host_designate_spec inst R hok gas regs m μ hR e.params (envOf e) hpar c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                      exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                    · rw [if_neg h18]
                      by_cases h19 : n = 19#u64
                      · rw [if_pos h19]
                        have hn : n.val = 19 := by rw [h19]; rfl
                        rw [hn, Spec.Acc.dispatch_19]
                        step with host_checkpoint_spec gas regs μ c hc as ⟨p, regs1, c1, h1, h2, h3, h4, h5, h6⟩
                        exact ⟨⟨h1, h2, h5, h3, by rw [h4]; exact hR⟩, h6⟩
                      · rw [if_neg h19]
                        by_cases h20 : n = 20#u64
                        · rw [if_pos h20]
                          have hn : n.val = 20 := by rw [h20]; rfl
                          rw [hn, Spec.Acc.dispatch_20]
                          step with host_new_spec hs hH inst R hok gas regs m μ hR e.slot (envOf e) hslot c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                          exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                        · rw [if_neg h20]
                          by_cases h21 : n = 21#u64
                          · rw [if_pos h21]
                            have hn : n.val = 21 := by rw [h21]; rfl
                            rw [hn, Spec.Acc.dispatch_21]
                            step with host_upgrade_spec inst R hok gas regs m μ hR c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                            exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                          · rw [if_neg h21]
                            by_cases h22 : n = 22#u64
                            · rw [if_pos h22]
                              have hn : n.val = 22 := by rw [h22]; rfl
                              rw [hn, Spec.Acc.dispatch_22]
                              step with host_transfer_spec inst R hok gas regs m μ hR e.params (envOf e) hpar c hc hbal hxf h64 as ⟨p, regs1, m1, c1, ha, hb, _⟩
                              exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                            · rw [if_neg h22]
                              by_cases h23 : n = 23#u64
                              · rw [if_pos h23]
                                have hn : n.val = 23 := by rw [h23]; rfl
                                rw [hn, Spec.Acc.dispatch_23]
                                step with host_eject_spec gas regs μ e.slot (envOf e) hslot c hc hself hbal h64 as ⟨p, regs1, c1, h1, h2, h3, h4, h5, h6, _, _⟩
                                exact ⟨⟨h1, h2, h5, h3, by rw [h4]; exact hR⟩, h6⟩
                              · rw [if_neg h23]
                                by_cases h24 : n = 24#u64
                                · rw [if_pos h24]
                                  have hn : n.val = 24 := by rw [h24]; rfl
                                  rw [hn, Spec.Acc.dispatch_24]
                                  step with host_query_spec hs hH inst R hok gas regs m μ hR c hc hself h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                                  exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                                · rw [if_neg h24]
                                  by_cases h25 : n = 25#u64
                                  · rw [if_pos h25]
                                    have hn : n.val = 25 := by rw [h25]; rfl
                                    rw [hn, Spec.Acc.dispatch_25]
                                    step with host_solicit_spec hs hH inst R hok gas regs m μ hR e.slot (envOf e) hslot c hc hcap h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                                    exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                                  · rw [if_neg h25]
                                    by_cases h26 : n = 26#u64
                                    · rw [if_pos h26]
                                      have hn : n.val = 26 := by rw [h26]; rfl
                                      rw [hn, Spec.Acc.dispatch_26]
                                      step with host_forget_spec hs hH inst R hok gas regs m μ hR e.slot e.params (envOf e) hpar hslot c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                                      exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                                    · rw [if_neg h26]
                                      by_cases h27 : n = 27#u64
                                      · rw [if_pos h27]
                                        have hn : n.val = 27 := by rw [h27]; rfl
                                        rw [hn, Spec.Acc.dispatch_27]
                                        step with host_yield_spec inst R hok gas regs m μ hR c hc h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                                        exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                                      · rw [if_neg h27]
                                        by_cases h28 : n = 28#u64
                                        · rw [if_pos h28]
                                          have hn : n.val = 28 := by rw [h28]; rfl
                                          rw [hn, Spec.Acc.dispatch_28]
                                          step with host_provide_spec hs hH inst R hok gas regs m μ hR c hc hpv h64 as ⟨p, regs1, m1, c1, ha, hb⟩
                                          exact ⟨⟨ha.1, ha.2.1, ha.2.2.2.2, ha.2.2.1, ha.2.2.2.1⟩, hb⟩
                                        · rw [if_neg h28]
                                          by_cases h29 : n = 29#u64
                                          · rw [if_pos h29]
                                            have hn : n.val = 29 := by rw [h29]; rfl
                                            rw [hn, Spec.Acc.dispatch_29]
                                            step with host_supervisor_spec gas regs μ c hc h64 as ⟨p, regs1, c1, h1, h2, h3, h4, h5, h6⟩
                                            exact ⟨⟨h1, h2, h5, h3, by rw [h4]; exact hR⟩, h6⟩
                                          · rw [if_neg h29]
                                            have hnv : n.val ∉ [0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by
                                              simp only [List.mem_cons, List.not_mem_nil, or_false]
                                              intro hh
                                              rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
                                                first | exact h0 (UScalar.eq_of_val_eq hh) | exact h1 (UScalar.eq_of_val_eq hh) | exact h2 (UScalar.eq_of_val_eq hh) | exact h3 (UScalar.eq_of_val_eq hh) | exact h4 (UScalar.eq_of_val_eq hh) | exact h5 (UScalar.eq_of_val_eq hh) | exact h6 (UScalar.eq_of_val_eq hh) | exact h16 (UScalar.eq_of_val_eq hh) | exact h17 (UScalar.eq_of_val_eq hh) | exact h18 (UScalar.eq_of_val_eq hh) | exact h19 (UScalar.eq_of_val_eq hh) | exact h20 (UScalar.eq_of_val_eq hh) | exact h21 (UScalar.eq_of_val_eq hh) | exact h22 (UScalar.eq_of_val_eq hh) | exact h23 (UScalar.eq_of_val_eq hh) | exact h24 (UScalar.eq_of_val_eq hh) | exact h25 (UScalar.eq_of_val_eq hh) | exact h26 (UScalar.eq_of_val_eq hh) | exact h27 (UScalar.eq_of_val_eq hh) | exact h28 (UScalar.eq_of_val_eq hh) | exact h29 (UScalar.eq_of_val_eq hh)
                                            rw [Spec.Acc.dispatch_other _ _ _ _ _ _ hnv]
                                            step with host_unknown_spec gas regs as ⟨p, regs1, h1, h2, h3⟩
                                            by_cases hg : gas.val < 1000
                                            · simp only [hg, ↓reduceIte] at h1 h2 ⊢
                                              exact ⟨⟨h1, h2, rfl, h3, hR⟩, hc⟩
                                            · simp only [hg, ↓reduceIte] at h1 h2 ⊢
                                              exact ⟨⟨h1, h2, rfl, h3, hR⟩, hc⟩

end Refines.JamAccumulate
