import Refines.JamAccumulate.PsiA
import Spec.JamAccumulate.AccPar

/-! # Δ* refines jam-lean's (GP v0.8.1 eq. `accpar`)

`crates/jam-accumulate/src/delta.rs` against jam-lean's `accPar` (through `Spec.Acc.accPar_eq`,
`oOf_eq`, `ssOf_eq_of`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Delta

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work Bridge.Pvm
  Refines.JamPvm Refines.JamAccumulate Refines.JamCollections Refines.JamAccumulate.PsiA

/-! ## Outcomes by service -/

theorem find_out_loop_spec (v : Slice delta.Outcome) (s : U32) (i : Usize) (hi : i.val ≤ v.length) :
    delta.find_out_loop v s i ⦃ o =>
      match o with
      | some x => ∃ o' ∈ v.val, o'.service = s ∧ o'.out = x
      | none => ∀ o' ∈ v.val.drop i.val, o'.service ≠ s ⦄ := by
  unfold delta.find_out_loop
  simp only []
  split
  · have hlt : i.val < v.val.length := by scalar_tac
    step as ⟨o, ho⟩
    split
    · rename_i hs
      simp only [WP.spec_ok]
      exact ⟨o, by rw [ho]; exact List.getElem_mem hlt, hs, rfl⟩
    · rename_i hs
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (find_out_loop_spec v s i2 (by scalar_tac))
      intro r hr
      cases r with
      | some x => exact hr
      | none =>
        intro o' ho'
        rw [List.drop_eq_getElem_cons hlt] at ho'
        rcases List.mem_cons.mp ho' with h | h
        · rw [h, ← ho]; exact hs
        · exact hr o' (by rw [hi2]; exact h)
  · simp only [WP.spec_ok]
    intro o' ho'
    simp [List.drop_eq_nil_of_le (show v.val.length ≤ i.val by scalar_tac)] at ho'
termination_by v.length - i.val
decreasing_by scalar_decr_tac

theorem find_out_spec (v : Slice delta.Outcome) (s : U32) :
    delta.find_out v s ⦃ o =>
      match o with
      | some x => ∃ o' ∈ v.val, o'.service = s ∧ o'.out = x
      | none => ∀ o' ∈ v.val, o'.service ≠ s ⦄ := by
  unfold delta.find_out
  apply WP.spec_mono (find_out_loop_spec v s 0#usize (by simp))
  intro o ho; cases o <;> simpa using ho

theorem clone_out_spec (o : outer.AccOut) : delta.clone_out o ⦃ r => r = o ⦄ := by
  unfold delta.clone_out
  have h1 : ctx.PartialState.Insts.CoreCloneClone.clone o.state = ok o.state := cloneId_partialState _
  have h2 := cloneId_sortedSet_u32 o.modified
  have h3 : alloc.vec.CloneVec.clone jam_work.DeferredTransfer.Insts.CoreCloneClone o.xfers = ok o.xfers :=
    cloneId_vec cloneId_transfer o.xfers
  have h4 : alloc.vec.CloneVec.clone ctx.Provision.Insts.CoreCloneClone o.provisions = ok o.provisions :=
    cloneId_vec cloneId_provision o.provisions
  simp only [jam_collections.SortedSet.Insts.CoreCloneClone] at h2
  simp only [h1, h2, h3, h4, bind_ok, WP.spec_ok]

theorem discard_out_spec (e : ctx.PartialState) (o : outer.AccOut) (he : StateInv e) (ho : AccOutInv o) :
    delta.discard_out e o ⦃ r =>
      accOutOf r = ⟨partialStateOf e, ∅, [], none, (accOutOf o).gasUsed, (accOutOf o).provisions⟩ ∧
      AccOutInv r ⦄ := by
  unfold delta.discard_out
  have h1 : ctx.PartialState.Insts.CoreCloneClone.clone e = ok e := cloneId_partialState _
  have h4 : alloc.vec.CloneVec.clone ctx.Provision.Insts.CoreCloneClone o.provisions = ok o.provisions :=
    cloneId_vec cloneId_provision o.provisions
  simp only [h1, h4, bind_ok]
  step with sortedSet_empty_spec _ u32Nat as ⟨ss, hss, hssi⟩
  refine ⟨?_, he, hssi, ho.2.2⟩
  simp [accOutOf, hss, alloc.vec.Vec.new]

/-! ## Δ₁ of every needed service -/

/-- jam-lean's Δ₁ of `s` on the bridged arguments. -/
abbrev oneJ (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
    (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
    (s : Nat) : JAM.AccOut :=
  JAM.accOne (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
    (r.val.map workReport) (sortedMap u32Nat (·.val) f) s

/-- `acc_one_spec`'s hypotheses for service `s`. -/
def OneOK (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (s : Nat) : Prop :=
  (∀ a, (accountsOf e.accounts).get? s = some a →
    Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s a
      (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s)).accounts) ∧
  (JAM.Codec.varSeq JAM.AccumulateInput.encode
    (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s)).length ≤ Usize.max ∧
  (∀ k a, (accountsOf e.accounts).get? k = some a →
    a.entries.size + min (Spec.Acc.accGas (t.val.map transferOf) (r.val.map workReport)
      (sortedMap u32Nat (·.val) f) s) (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1)

theorem run_needed_loop_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_shuffle.Hasher T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max)
    (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (ns : Slice U32)
    (he : StateInv e) (hf : MapInv u32Nat f) (hlen : t.length + digestCount r.val ≤ Usize.max)
    (hok1 : ∀ s ∈ ns.val, OneOK e t r f s.val) :
    ∀ (inv : I) (v : alloc.vec.Vec delta.Outcome) (i : Usize), i.val ≤ ns.length →
      v.val.map (·.service) = ns.val.take i.val →
      (∀ o ∈ v.val, accOutOf o.out = oneJ params entropy slot e t r f o.service.val ∧ AccOutInv o.out) →
      delta.run_needed_loop invI memI inst inv params entropy slot e t r f ns v i ⦃ x =>
        x.1.val.map (·.service) = ns.val ∧
        ∀ o ∈ x.1.val, accOutOf o.out = oneJ params entropy slot e t r f o.service.val ∧ AccOutInv o.out ⦄ := by
  intro inv v i hi hv hvo
  unfold delta.run_needed_loop
  simp only []
  split
  · have hlt : i.val < ns.val.length := by scalar_tac
    step as ⟨s, hs⟩
    have hsm : s ∈ ns.val := by rw [hs]; exact List.getElem_mem hlt
    obtain ⟨o1, o2, o3⟩ := hok1 s hsm
    step with acc_one_spec invI memI inst R hinv hok hH h64 inv params entropy slot e t r f s he hf hlen
      o1 o2 o3 as ⟨out, inv1, hout, houti⟩
    have hvl : v.val.length = i.val := by
      have := congrArg List.length hv; simp at this; omega
    step with alloc.vec.Vec.push_spec v ({ service := s, out } : delta.Outcome) (by
      have := ns.property; simp [alloc.vec.Vec.length]; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    apply run_needed_loop_spec invI memI inst R hinv hok hH h64 params entropy slot e t r f ns he hf hlen hok1
      inv1 v1 i3 (by scalar_tac)
    · rw [hv1, hi3, List.map_append, hv, List.take_succ_eq_append_getElem hlt, ← hs]; rfl
    · intro o ho
      rw [hv1] at ho
      rcases List.mem_append.mp ho with h | h
      · exact hvo o h
      · simp at h; subst h; exact ⟨hout, houti⟩
  · simp only [WP.spec_ok]
    refine ⟨?_, hvo⟩
    rw [hv]; exact List.take_of_length_le (by scalar_tac)
termination_by inv v i => ns.length - i.val
decreasing_by scalar_decr_tac

/-! ## N -/

/-- jam-lean's outcome of `s` given the needed services `ns`: Δ₁ if needed, else nothing done. -/
abbrev oJ (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
    (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
    (ns : List Nat) (s : Nat) : JAM.AccOut :=
  if s ∈ ns then oneJ params entropy slot e t r f s else Spec.Acc.noOut (partialStateOf e)

/-- $N$ applied to `s`'s outcome, given the needed services. -/
abbrev accJ (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
    (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
    (ns : List Nat) (s : Nat) : JAM.AccOut :=
  JAM.discardIfBoth (partialStateOf e) s (JAM.effectiveSupervisor (accountsOf e.accounts) s)
    (oJ params entropy slot e t r f ns s)
    (oJ params entropy slot e t r f ns (JAM.effectiveSupervisor (accountsOf e.accounts) s))

/-- The raw outcomes: one per needed service, in order, each jam-lean's Δ₁. -/
def RawOK (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
    (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
    (ns : List U32) (raw : List delta.Outcome) : Prop :=
  raw.map (·.service) = ns ∧
  ∀ o ∈ raw, accOutOf o.out = oneJ params entropy slot e t r f o.service.val ∧ AccOutInv o.out

theorem mem_ns_of_raw {ns : List U32} {raw : List delta.Outcome} (hm : raw.map (·.service) = ns)
    (o : delta.Outcome) (ho : o ∈ raw) : o.service.val ∈ ns.map (·.val) := by
  rw [← hm, List.map_map]; exact List.mem_map.mpr ⟨o, ho, rfl⟩

theorem not_mem_ns_of_raw {ns : List U32} {raw : List delta.Outcome} (hm : raw.map (·.service) = ns)
    (u : U32) (hu : ∀ o ∈ raw, o.service ≠ u) : u.val ∉ ns.map (·.val) := by
  rw [← hm, List.map_map]
  intro h
  obtain ⟨o, ho, he⟩ := List.mem_map.mp h
  exact hu o ho (UScalar.eq_of_val_eq he)

theorem discards_spec (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (raw : Slice delta.Outcome) (ns : List U32)
    (hraw : RawOK params entropy slot e t r f ns raw.val) (he : StateInv e)
    (s : U32) (os : outer.AccOut) (hos : AccOutInv os) :
    delta.discards e raw s os ⦃ b =>
      (b = true ↔ ((accOutOf os).modified.contains s.val ∧
        JAM.effectiveSupervisor (accountsOf e.accounts) s.val ≠ s.val ∧
        (oJ params entropy slot e t r f (ns.map (·.val))
          (JAM.effectiveSupervisor (accountsOf e.accounts) s.val)).modified.contains s.val)) ⦄ := by
  unfold delta.discards
  step with Refines.JamAccount.effective_supervisor_spec e.accounts s he.1.1 as ⟨u, hu⟩
  step with find_out_spec raw u as ⟨o, ho⟩
  rw [← hu]
  cases o with
  | none =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    have hnm := not_mem_ns_of_raw hraw.1 u ho
    simp [oJ, hnm, Spec.Acc.noOut]
  | some ou =>
    obtain ⟨o', ho', hs', hou⟩ := ho
    have hm := mem_ns_of_raw hraw.1 o' ho'
    rw [hs'] at hm
    obtain ⟨h1, h2⟩ := hraw.2 o' ho'
    rw [hou] at h1 h2
    apply WP.spec_mono (Refines.JamAccumulate.Outer.discarded_spec s u os ou hos.2.1 h2.2.1)
    intro b hb
    rw [hb]
    simp only [oJ, hm, ↓reduceIte]
    rw [hs'] at h1; rw [h1]

end Refines.JamAccumulate.Delta
