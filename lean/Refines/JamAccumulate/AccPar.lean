import Refines.JamAccumulate.Delta
import Refines.JamAccumulate.SeqOK
import Spec.JamAccumulate.Credit

/-! # Δ* refines jam-lean's `accPar` (GP v0.8.1 eq. `accpar`)

`acc_par_spec` assembles `Refines/JamAccumulate/Delta.lean`'s pieces against `Spec.Acc.accPar_eq`. Its
hypotheses on jam-lean's round are `RoundOK` (`SeqOK.lean`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.AccPar

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work Bridge.Pvm
  Refines.JamPvm Refines.JamAccumulate Refines.JamCollections Refines.JamAccumulate.PsiA
  Refines.JamAccumulate.Delta Refines.JamAccumulate.Seq

/-- With the needed list `ns` holding exactly jam-lean's needed services, `accJ` is jam-lean's `accOf`. -/
theorem accJ_eq (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
    (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
    (ns : List Nat)
    (hns : ∀ x, x ∈ ns ↔ x ∈ Spec.Acc.neededOf (partialStateOf e)
      (Spec.Acc.ssOf (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f))) :
    accJ params entropy slot e t r f ns = Spec.Acc.accOf (paramsOf params) (octets32 entropy) slot.val
      (partialStateOf e) (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) := by
  funext s
  simp only [accJ, oJ, Spec.Acc.accOf, Spec.Acc.oOf_eq, hns]
  rfl

/-- **Δ\* refines jam-lean's `accPar`.** Given the invoker, memory and hasher refinements, the state and
    free-gas invariants, the round's supply below $2^{64}$ (`SeqFits`'s per-round conjunct, over the
    round's transfers) and `RoundOK` on jam-lean's round, `acc_par` returns jam-lean's
    `accPar` result: the post-state, $\mathbf{t}'$, $\mathbf{b}$ and $\mathbf{u}$ through the bridges, or
    the same conflict. The post-state satisfies `StateInv`. -/
theorem acc_par_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max)
    (inv : I) (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (he : StateInv e) (hf : MapInv u32Nat f)
    (hsup : Spec.Acc.supply (accountsOf e.accounts) (t.val.map transferOf) < 2 ^ 64)
    (hround : RoundOK (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
      (r.val.map workReport) (sortedMap u32Nat (·.val) f)) :
    delta.acc_par invI memI inst inv params entropy slot e t r f ⦃ x =>
      match x.1 with
      | .Ok (e', t', b, u) =>
        JAM.accPar (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
            (r.val.map workReport) (sortedMap u32Nat (·.val) f) =
          .ok (partialStateOf e', t'.val.map transferOf, b.val.map outputOf, u.val.map gasUseOf) ∧
        StateInv e'
      | .Err err =>
        JAM.accPar (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
            (r.val.map workReport) (sortedMap u32Nat (·.val) f) = .error (accErrorOf err) ⦄ := by
  unfold RoundOK at hround
  obtain ⟨hlen0, hone, hent, hxf, hpc, hcap⟩ := hround
  unfold delta.acc_par
  step with services_spec h64 t r f hf as ⟨ss, hss, hssOf⟩
  simp only [jam_collections.SortedSet.as_slice, bind_ok]
  step with needed_spec h64 e he (alloc.vec.Vec.deref ss) as ⟨nset, hn, hnm⟩
  have hssv : (alloc.vec.Vec.deref ss).val = ss.val := by simp [alloc.vec.Vec.deref]
  have hnv : (alloc.vec.Vec.deref nset).val = nset.val := by simp [alloc.vec.Vec.deref]
  rw [hssv, ← hssOf] at hnm
  have hlen : t.length + digestCount r.val ≤ Usize.max := by
    simpa [digestCount, workReport, Function.comp_def] using hlen0
  have hok1 : ∀ s ∈ (alloc.vec.Vec.deref nset).val, OneOK e t r f s.val := by
    intro s hs
    rw [hnv] at hs
    have hm := (hnm s.val).mp (List.mem_map_of_mem hs)
    refine ⟨fun a ha => Spec.Acc.balanceBound_credited _ _ _ _ a ha hsup, hone s.val hm, fun k a ha => ?_⟩
    have h1 := hent k a ha
    have h2 : min (Spec.Acc.accGas (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f)
        s.val) (2 ^ 64 - 1) / 2193 ≤ (2 ^ 64 - 1) / 2193 := Nat.div_le_div_right (Nat.min_le_right _ _)
    omega
  have hv0 : (alloc.vec.Vec.new delta.Outcome).val = [] := rfl
  unfold delta.run_needed
  step with run_needed_loop_spec invI memI inst R hinv hok hH h64 params entropy slot e t r f _ he hf hlen hok1
    inv (alloc.vec.Vec.new delta.Outcome) 0#usize (by simp) (by simp [hv0]) (by intro o ho; simp [hv0] at ho)
    as ⟨raw, inv1, hraw1, hraw2⟩
  have hrv : (alloc.vec.Vec.deref raw).val = raw.val := by simp [alloc.vec.Vec.deref]
  unfold delta.acc_outcomes
  step with acc_outcomes_loop_spec params entropy slot e t r f (alloc.vec.Vec.deref raw)
    (alloc.vec.Vec.deref nset).val ⟨by rw [hrv]; exact hraw1, by rw [hrv]; exact hraw2⟩ he
    (alloc.vec.Vec.new delta.Outcome) 0#usize (by simp) (by simp [hv0]) (by intro o ho; simp [hv0] at ho)
    as ⟨accs, ha1, ha2⟩
  have hacc : AccsOK params entropy slot e t r f (alloc.vec.Vec.deref nset).val (alloc.vec.Vec.deref accs).val := by
    have : (alloc.vec.Vec.deref accs).val = accs.val := by simp [alloc.vec.Vec.deref]
    rw [this]; exact ⟨ha1, ha2⟩
  have hA := accJ_eq params entropy slot e t r f ((alloc.vec.Vec.deref nset).val.map (·.val))
    (by intro x; rw [hnv]; exact hnm x)
  generalize (alloc.vec.Vec.deref nset).val = ns at hacc hA
  unfold delta.gas_list
  step with gas_list_loop_spec params entropy slot e t r f ns _ hacc (alloc.vec.Vec.deref ss)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new]) as ⟨u, hu⟩
  unfold delta.yields
  step with yields_loop_spec params entropy slot e t r f ns _ hacc (alloc.vec.Vec.deref ss)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new]) as ⟨b, hb⟩
  have hfit : XfersFit params entropy slot e t r f ns (alloc.vec.Vec.deref ss).val := by
    unfold XfersFit
    rw [hssv]
    rw [hssOf, ← hA, List.flatMap_map] at hxf
    exact hxf
  unfold delta.xfers_out
  step with xfers_out_loop_spec params entropy slot e t r f ns _ hacc (alloc.vec.Vec.deref ss) hfit
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new]) as ⟨t2, ht2⟩
  step with m_map_spec params entropy slot e t r f ns _ hacc he h64 as ⟨m, hm, hmi⟩
  step with new_accounts_spec params entropy slot e t r f ns _ hacc he h64 (alloc.vec.Vec.deref ss) as ⟨r1, hr1⟩
  rw [hssv] at hu hb ht2 hr1
  have hcn : ∀ n, JAM.collectNew (partialStateOf e).accounts ((Spec.Acc.ssOf (t.val.map transferOf)
      (r.val.map workReport) (sortedMap u32Nat (·.val) f)).map fun s => (Spec.Acc.accOf (paramsOf params)
      (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf) (r.val.map workReport)
      (sortedMap u32Nat (·.val) f) s).state.accounts) = n ↔
      JAM.collectNew (accountsOf e.accounts) ((ss.val.map (·.val)).map fun s =>
        (accJ params entropy slot e t r f (ns.map (·.val)) s).state.accounts) = n := by
    intro n; rw [hssOf, ← hA]; rfl
  rw [Spec.Acc.accPar_eq]
  cases r1 with
  | Err err =>
    simp only [WP.spec_ok]
    have h := (hcn _).mpr hr1
    simp only [] at h ⊢
    rw [h]
  | Ok n =>
    obtain ⟨hn, hni⟩ := hr1
    have hnJ := (hcn _).mpr hn
    simp only []
    step with merge_new_spec h64 m n hmi hni as ⟨mg, hmg, hmgi⟩
    have hpc' : provCount params entropy slot e t r f ns (alloc.vec.Vec.deref ss).val < Usize.max := by
      unfold provCount
      rw [hssv]
      rw [hssOf, ← hA, List.map_map] at hpc
      exact hpc
    step with provisions_union_spec params entropy slot e t r f ns _ hacc (alloc.vec.Vec.deref ss) hpc'
      as ⟨p, hp, hpi⟩
    rw [hssv] at hp
    have hpv : (alloc.vec.Vec.deref p).val = p.val := by simp [alloc.vec.Vec.deref]
    have hprovs : Spec.Acc.provsOf (paramsOf params) (octets32 entropy) slot.val (partialStateOf e)
        (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) = sortedSet provOf p := by
      rw [hp]; unfold Spec.Acc.provsOf; rw [hssOf, ← hA]
    have hmOf : Spec.Acc.mOf (paramsOf params) (octets32 entropy) slot.val (partialStateOf e)
        (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) = accountsOf m := by
      rw [hm]; unfold Spec.Acc.mOf; rw [← hA]; rfl
    have hmerged : Spec.Acc.mergedOf (paramsOf params) (octets32 entropy) slot.val (partialStateOf e)
        (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) (accountsOf n) =
        accountsOf mg := by
      rw [hmg]; unfold Spec.Acc.mergedOf; rw [hmOf]
    have hpcap : Outer.ProvCap mg (alloc.vec.Vec.deref p).length := by
      intro en hen
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hen
      have hget : (accountsOf mg).get? mg.val[j].key.val = some (accountOf mg.val[j].value) := by
        rw [Std.ExtTreeMap.get?_eq_getElem?]
        exact sortedMap_getElem?_of_found u32Nat accountOf mg hmgi.1 _ j hj rfl
      rw [← hmerged] at hget
      obtain ⟨h1, h2⟩ := hcap _ hnJ _ _ hget
      have hai := hmgi.2 _ hen
      rw [hprovs, ← setInv_length_size p hpi] at h2
      refine ⟨?_, ?_⟩
      · rw [Outer.mapInv_length_size key27 bytes _ hai.1]; exact h1
      · rw [Outer.mapInv_length_size octets32 bytes _ hai.2]
        simp only [Slice.length, hpv]; exact h2
    step with Outer.integrate_provisions_spec inst hH mg slot (alloc.vec.Vec.deref p) hmgi hpcap h64
      as ⟨acs, hacs, hacsi⟩
    step with privileged_state_spec params entropy slot e t r f ns _ hacc he acs as ⟨st, hst1, hst2, hst3⟩
    refine ⟨?_, ⟨by rw [hst2]; exact hacsi, hst3⟩⟩
    rw [hnJ]
    simp only [Except.ok.injEq, Prod.mk.injEq]
    rw [hssOf, ← hA]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hst1]
      unfold Spec.Acc.parState
      rw [hmerged, hprovs, ← hA, Spec.Acc.integrateProvisions_eq, sortedSet_toList provOf p hpi, hacs, hpv]
    · rw [ht2, List.flatMap_map]
    · rw [show b.val.map outputOf = b.val.map (fun p => (p.1.val, octets32 p.2)) from rfl, hb]
      simp [List.filterMap_map, show (alloc.vec.Vec.new (U32 × Std.Array U8 32#usize)).val = [] from rfl]
    · rw [show u.val.map gasUseOf = u.val.map (fun p => (p.1.val, p.2.val)) from rfl, hu]
      simp [Function.comp_def, show (alloc.vec.Vec.new (U32 × U64)).val = [] from rfl]

end Refines.JamAccumulate.AccPar
