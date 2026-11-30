import Refines.JamAccumulate.PsiA
import Spec.JamAccumulate.AccPar
import Refines.JamAccumulate.Provide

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
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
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

theorem n_out_spec (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (raw : Slice delta.Outcome) (ns : List U32)
    (hraw : RawOK params entropy slot e t r f ns raw.val) (he : StateInv e) (i : Usize) (hi : i.val < raw.length) :
    delta.n_out e raw i ⦃ x =>
      accOutOf x = accJ params entropy slot e t r f (ns.map (·.val)) (raw.val[i.val]'(by scalar_tac)).service.val ∧
      AccOutInv x ⦄ := by
  unfold delta.n_out
  step as ⟨o, ho⟩
  have hom : o ∈ raw.val := by rw [ho]; exact List.getElem_mem _
  obtain ⟨h1, h2⟩ := hraw.2 o hom
  have hm := mem_ns_of_raw hraw.1 o hom
  step with discards_spec params entropy slot e t r f raw ns hraw he o.service o.out h2 as ⟨b, hb⟩
  rw [← ho]
  have hos : oJ params entropy slot e t r f (ns.map (·.val)) o.service.val = accOutOf o.out := by
    simp only [oJ, hm, ↓reduceIte, h1]
  simp only [accJ, Spec.Acc.discardIfBoth_eq, hos]
  split
  · rename_i hbt
    have hc := hb.mp hbt
    step with discard_out_spec e o.out he h2 as ⟨x, hx, hxi⟩
    refine ⟨?_, hxi⟩
    rw [hx, if_pos hc]
  · rename_i hbf
    have hc : ¬ _ := fun h => hbf (hb.mpr h)
    step with clone_out_spec o.out as ⟨x, hx⟩
    rw [hx]
    exact ⟨by rw [if_neg hc], h2⟩

theorem acc_outcomes_loop_spec (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (raw : Slice delta.Outcome) (ns : List U32)
    (hraw : RawOK params entropy slot e t r f ns raw.val) (he : StateInv e) :
    ∀ (v : alloc.vec.Vec delta.Outcome) (i : Usize), i.val ≤ raw.length →
      v.val.map (·.service) = (raw.val.take i.val).map (·.service) →
      (∀ o ∈ v.val, accOutOf o.out = accJ params entropy slot e t r f (ns.map (·.val)) o.service.val ∧
        AccOutInv o.out) →
      delta.acc_outcomes_loop e raw v i ⦃ x =>
        x.val.map (·.service) = ns ∧
        ∀ o ∈ x.val, accOutOf o.out = accJ params entropy slot e t r f (ns.map (·.val)) o.service.val ∧
          AccOutInv o.out ⦄ := by
  intro v i hi hv hvo
  unfold delta.acc_outcomes_loop
  simp only []
  split
  · have hlt : i.val < raw.val.length := by scalar_tac
    step with n_out_spec params entropy slot e t r f raw ns hraw he i (by scalar_tac) as ⟨out, hout, houti⟩
    step as ⟨o, ho⟩
    have hvl : v.val.length = i.val := by
      have := congrArg List.length hv; simp at this; omega
    step with alloc.vec.Vec.push_spec v { o with out } (by
      have := raw.property; simp [alloc.vec.Vec.length]; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨i2, hi2⟩
    apply acc_outcomes_loop_spec params entropy slot e t r f raw ns hraw he v1 i2 (by scalar_tac)
    · rw [hv1, hi2, List.map_append, hv, List.take_succ_eq_append_getElem hlt, List.map_append, ← ho]; rfl
    · intro x hx
      rw [hv1] at hx
      rcases List.mem_append.mp hx with h | h
      · exact hvo x h
      · simp at h; subst h; rw [ho]; exact ⟨hout, houti⟩
  · simp only [WP.spec_ok]
    refine ⟨?_, hvo⟩
    rw [hv, List.take_of_length_le (by scalar_tac), hraw.1]
termination_by v i => raw.length - i.val
decreasing_by scalar_decr_tac

/-! ## Reading the outcomes by service -/

/-- The $N$-applied outcomes: one per needed service, each jam-lean's `accJ`. -/
def AccsOK (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
    (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
    (ns : List U32) (accs : List delta.Outcome) : Prop :=
  accs.map (·.service) = ns ∧
  ∀ o ∈ accs, accOutOf o.out = accJ params entropy slot e t r f (ns.map (·.val)) o.service.val ∧ AccOutInv o.out

section
variable (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
  (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
  (ns : List U32) (accs : Slice delta.Outcome)

theorem acc_ref_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.acc_ref accs s ⦃ o =>
      (∀ x, o = some x → accOutOf x = accJ params entropy slot e t r f (ns.map (·.val)) s.val ∧ AccOutInv x) ∧
      (o = none → accJ params entropy slot e t r f (ns.map (·.val)) s.val = Spec.Acc.noOut (partialStateOf e)) ⦄ := by
  unfold delta.acc_ref
  apply WP.spec_mono (find_out_spec accs s)
  intro o ho
  cases o with
  | some x =>
    obtain ⟨o', ho', hs, hx⟩ := ho
    refine ⟨fun y hy => ?_, fun h => by cases h⟩
    cases hy
    obtain ⟨h1, h2⟩ := hacc.2 o' ho'
    rw [← hx, ← hs]; exact ⟨h1, h2⟩
  | none =>
    refine ⟨fun y hy => (by cases hy), fun _ => ?_⟩
    have hnm := not_mem_ns_of_raw hacc.1 s ho
    simp [accJ, oJ, hnm, Spec.Acc.discardIfBoth_eq, Spec.Acc.noOut]

theorem gas_of_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.gas_of accs s ⦃ g => g.val = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).gasUsed ⦄ := by
  unfold delta.gas_of
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none => simp [h2 rfl, Spec.Acc.noOut]
  | some x => rw [(h1 x rfl).1.symm]; simp [accOutOf]

theorem yield_of_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.yield_of accs s ⦃ y => y.map octets32 = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).yield ⦄ := by
  unfold delta.yield_of
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none => simp [h2 rfl, Spec.Acc.noOut]
  | some x => rw [(h1 x rfl).1.symm]; simp [accOutOf]

theorem xfers_of_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.xfers_of accs s ⦃ v => v.val.map transferOf = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers ⦄ := by
  unfold delta.xfers_of
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none => simp [h2 rfl, Spec.Acc.noOut, alloc.vec.Vec.new]
  | some x =>
    have hc : alloc.vec.CloneVec.clone jam_work.DeferredTransfer.Insts.CoreCloneClone x.xfers = ok x.xfers :=
      cloneId_vec cloneId_transfer x.xfers
    simp only [hc, WP.spec_ok]
    rw [(h1 x rfl).1.symm]; simp [accOutOf]

theorem get_account_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (k : U32)
    (hd : AccountsInv d) :
    delta.get_account d k ⦃ o => o.map accountOf = (accountsOf d).get? k.val ∧ ∀ a, o = some a → AcctInv a ⦄ := by
  unfold delta.get_account
  step with Refines.JamAccumulate.Outer.sortedMap_get_mem_spec _ u32Nat accountOf u32_keyRefines d k hd.1
    as ⟨o, ho, hmem⟩
  have hget : (accountsOf d).get? k.val = o.map accountOf := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, ho]; rfl
  rw [hget]
  cases o with
  | none => simp
  | some a =>
    have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone a = ok a := cloneId_account a
    simp only [hcl, bind_ok, WP.spec_ok]
    obtain ⟨e', he', hea⟩ := hmem a rfl
    refine ⟨by first | rfl | trivial, ?_⟩
    intro b hb
    simp only [Option.some.injEq] at hb
    rw [← hb, ← hea]; exact hd.2 e' he'

theorem account_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e) (s k : U32) :
    delta.account_in e accs s k ⦃ o =>
      o.map accountOf = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts.get? k.val ∧
      ∀ a, o = some a → AcctInv a ⦄ := by
  unfold delta.account_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    rw [h2 rfl]
    exact get_account_spec e.accounts k he.1
  | some x =>
    have hx := h1 x rfl
    rw [← hx.1]
    exact get_account_spec x.state.accounts k hx.2.1.1

theorem modified_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s k : U32) :
    delta.modified_in accs s k ⦃ b =>
      b = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).modified.contains k.val ⦄ := by
  unfold delta.modified_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none => simp [h2 rfl, Spec.Acc.noOut]
  | some x =>
    have hx := h1 x rfl
    rw [← hx.1]
    exact sortedSet_contains_spec _ u32Nat u32_keyRefines x.modified k hx.2.2.1

theorem accounts_of_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e) (s : U32) :
    delta.accounts_of e accs s ⦃ d =>
      accountsOf d = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts ∧ AccountsInv d ⦄ := by
  unfold delta.accounts_of
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    have hcl := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account e.accounts
    simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at hcl
    simp only [hcl, WP.spec_ok, h2 rfl, Spec.Acc.noOut]
    exact ⟨by first | rfl | trivial, he.1⟩
  | some x =>
    have hx := h1 x rfl
    have hcl := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account x.state.accounts
    simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at hcl
    simp only [hcl, WP.spec_ok, ← hx.1]
    exact ⟨by first | rfl | trivial, hx.2.1.1⟩

theorem usize_to_u64 (c : Usize) : (UScalar.cast UScalarTy.U64 c).val = c.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  apply Nat.mod_eq_of_lt; have := Bridge.Pvm.usize_max_lt; scalar_tac

theorem assigner_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) (c : Usize) :
    delta.assigner_in e accs s c ⦃ x =>
      x.val = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.assigners.getD c.val 0 ⦄ := by
  unfold delta.assigner_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (Refines.JamAccumulate.get_or_zero_spec _ _)
    intro x hx; rw [hx, h2 rfl, usize_to_u64]; simp [Spec.Acc.noOut, partialStateOf, alloc.vec.Vec.deref]
  | some x =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (Refines.JamAccumulate.get_or_zero_spec _ _)
    intro y hy; rw [hy, ← (h1 x rfl).1, usize_to_u64]; simp [accOutOf, partialStateOf, alloc.vec.Vec.deref]

theorem queue_at_spec (q : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (c : Usize) :
    delta.queue_at q c ⦃ v => v.val.map octetsOf = (q.val.map fun x => x.val.map octetsOf).getD c.val [] ⦄ := by
  unfold delta.queue_at
  simp only []
  split
  · step as ⟨v, hv⟩
    have hc : alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) v = ok v :=
      cloneId_vec (cloneId_array cloneId_u8) v
    simp only [hc, WP.spec_ok]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← hv]; rfl
  · simp only [WP.spec_ok]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; scalar_tac)]; simp [alloc.vec.Vec.new]

theorem queue_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) (c : Usize) :
    delta.queue_in e accs s c ⦃ v =>
      v.val.map octetsOf = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.authQueue.getD c.val [] ⦄ := by
  unfold delta.queue_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    apply WP.spec_mono (queue_at_spec _ c)
    intro v hv; rw [hv, h2 rfl]; simp [Spec.Acc.noOut, partialStateOf, alloc.vec.Vec.deref]
  | some x =>
    apply WP.spec_mono (queue_at_spec _ c)
    intro v hv; rw [hv, ← (h1 x rfl).1]; simp [accOutOf, partialStateOf, alloc.vec.Vec.deref]

theorem staging_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.staging_in e accs s ⦃ v =>
      v.val.map octetsOf = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.staging ⦄ := by
  unfold delta.staging_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    have hc : alloc.vec.CloneVec.clone (core.clone.CloneArray 336#usize core.clone.CloneU8) e.staging = ok e.staging :=
      cloneId_vec (cloneId_array cloneId_u8) _
    simp only [hc, WP.spec_ok, h2 rfl]; rfl
  | some x =>
    have hc : alloc.vec.CloneVec.clone (core.clone.CloneArray 336#usize core.clone.CloneU8) x.state.staging =
        ok x.state.staging := cloneId_vec (cloneId_array cloneId_u8) _
    simp only [hc, WP.spec_ok, ← (h1 x rfl).1]; rfl

theorem privileges_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.privileges_in e accs s ⦃ p =>
      p.1.val = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.manager ∧
      p.2.1.val = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.delegator ∧
      p.2.2.val = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.registrar ⦄ := by
  unfold delta.privileges_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none => simp only [WP.spec_ok, h2 rfl]; exact ⟨rfl, rfl, rfl⟩
  | some x => simp only [WP.spec_ok, ← (h1 x rfl).1]; exact ⟨rfl, rfl, rfl⟩

theorem always_in_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e) (s : U32) :
    delta.always_in e accs s ⦃ m =>
      sortedMap u32Nat (·.val) m = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.alwaysAcc ∧
      MapInv u32Nat m ⦄ := by
  unfold delta.always_in
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    have hcl := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_u64 e.always_acc
    simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at hcl
    simp only [hcl, WP.spec_ok, h2 rfl]
    exact ⟨rfl, he.2⟩
  | some x =>
    have hx := h1 x rfl
    have hcl := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_u64 x.state.always_acc
    simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at hcl
    simp only [hcl, WP.spec_ok, ← hx.1]
    exact ⟨rfl, hx.2.1.2⟩

end

/-! ## $\mathbf{u}$, $\mathbf{b}$, $\mathbf{t}'$ -/

section
variable (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
  (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
  (ns : List U32) (accs : Slice delta.Outcome)

theorem gas_list_loop_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (ss : Slice U32) :
    ∀ (v : alloc.vec.Vec (U32 × U64)) (i : Usize), i.val ≤ ss.length → v.length ≤ i.val →
      delta.gas_list_loop accs ss v i ⦃ x =>
        x.val.map (fun p => (p.1.val, p.2.val)) = v.val.map (fun p => (p.1.val, p.2.val)) ++
          (ss.val.drop i.val).map (fun s => (s.val, (accJ params entropy slot e t r f (ns.map (·.val)) s.val).gasUsed)) ⦄ := by
  intro v i hi hv
  unfold delta.gas_list_loop
  simp only []
  split
  · have hlt : i.val < ss.val.length := by scalar_tac
    step as ⟨s, hs⟩
    step with gas_of_spec params entropy slot e t r f ns accs hacc s as ⟨g, hg⟩
    step with alloc.vec.Vec.push_spec v (s, g) (by have := ss.property; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    apply WP.spec_mono (gas_list_loop_spec hacc ss v1 i3 (by scalar_tac)
      (by simp [alloc.vec.Vec.length, hv1]; scalar_tac))
    intro x hx
    rw [hx, hv1, hi3, List.drop_eq_getElem_cons hlt (l := ss.val), ← hs]
    simp [hg]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show ss.val.length ≤ i.val by scalar_tac)]
termination_by v i => ss.length - i.val
decreasing_by scalar_decr_tac

theorem yields_loop_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (ss : Slice U32) :
    ∀ (v : alloc.vec.Vec (U32 × Std.Array U8 32#usize)) (i : Usize), i.val ≤ ss.length → v.length ≤ i.val →
      delta.yields_loop accs ss v i ⦃ x =>
        x.val.map (fun p => (p.1.val, octets32 p.2)) = v.val.map (fun p => (p.1.val, octets32 p.2)) ++
          (ss.val.drop i.val).filterMap (fun s =>
            (accJ params entropy slot e t r f (ns.map (·.val)) s.val).yield.map (s.val, ·)) ⦄ := by
  intro v i hi hv
  unfold delta.yields_loop
  simp only []
  split
  · have hlt : i.val < ss.val.length := by scalar_tac
    step as ⟨s, hs⟩
    step with yield_of_spec params entropy slot e t r f ns accs hacc s as ⟨o, ho⟩
    rw [List.drop_eq_getElem_cons hlt (l := ss.val), ← hs, List.filterMap_cons]
    cases o with
    | none =>
      simp only [bind_ok]
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (yields_loop_spec hacc ss v i3 (by scalar_tac) (by scalar_tac))
      intro x hx
      rw [hx, hi3, ← ho]; simp
    | some y =>
      simp only []
      step with alloc.vec.Vec.push_spec v (s, y) (by have := ss.property; scalar_tac) as ⟨v1, hv1⟩
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (yields_loop_spec hacc ss v1 i3 (by scalar_tac)
        (by simp [alloc.vec.Vec.length, hv1]; scalar_tac))
      intro x hx
      rw [hx, hv1, hi3, ← ho]; simp
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show ss.val.length ≤ i.val by scalar_tac)]
termination_by v i => ss.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem append_xfers_loop_spec (w : Slice jam_work.DeferredTransfer) :
    ∀ (v : alloc.vec.Vec jam_work.DeferredTransfer) (k : Usize), k.val ≤ w.length →
      v.length + (w.length - k.val) ≤ Usize.max →
      delta.append_xfers_loop w v k ⦃ x =>
        x.val.map transferOf = v.val.map transferOf ++ (w.val.drop k.val).map transferOf ∧
        x.length = v.length + (w.length - k.val) ⦄ := by
  intro v k hk hv
  unfold delta.append_xfers_loop
  simp only []
  split
  · have hlt : k.val < w.val.length := by scalar_tac
    step as ⟨dt, hdt⟩
    have hcl : jam_work.DeferredTransfer.Insts.CoreCloneClone.clone dt = ok dt := cloneId_transfer dt
    rw [hcl]; simp only [bind_ok]
    step with alloc.vec.Vec.push_spec v dt (by scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (append_xfers_loop_spec w v1 k1 (by scalar_tac)
      (by simp [alloc.vec.Vec.length, hv1]; scalar_tac))
    intro x hx
    refine ⟨?_, by rw [hx.2]; simp [alloc.vec.Vec.length, hv1]; scalar_tac⟩
    rw [hx.1, hv1, hk1, List.drop_eq_getElem_cons hlt (l := w.val), ← hdt]; simp
  · simp only [WP.spec_ok]
    refine ⟨by simp [List.drop_eq_nil_of_le (show w.val.length ≤ k.val by scalar_tac)], by scalar_tac⟩
termination_by v k => w.length - k.val
decreasing_by scalar_decr_tac

theorem append_xfers_spec (v : alloc.vec.Vec jam_work.DeferredTransfer) (w : Slice jam_work.DeferredTransfer)
    (hv : v.length + w.length ≤ Usize.max) :
    delta.append_xfers v w ⦃ x => x.val.map transferOf = v.val.map transferOf ++ w.val.map transferOf ∧
      x.length = v.length + w.length ⦄ := by
  unfold delta.append_xfers
  apply WP.spec_mono (append_xfers_loop_spec w v 0#usize (by simp) (by simpa using hv))
  intro x hx; simpa using hx

/-- $\mathbf{t}'$ fits a vector: the accumulated services' transfers number at most `usize::MAX`. -/
def XfersFit (ss : List U32) : Prop :=
  (ss.flatMap fun s => (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers).length ≤ Usize.max

theorem xfers_out_loop_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (ss : Slice U32)
    (hfit : XfersFit params entropy slot e t r f ns ss.val) :
    ∀ (v : alloc.vec.Vec jam_work.DeferredTransfer) (i : Usize), i.val ≤ ss.length →
      v.val.map transferOf = (ss.val.take i.val).flatMap (fun s =>
        (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers) →
      delta.xfers_out_loop accs ss v i ⦃ x =>
        x.val.map transferOf = ss.val.flatMap (fun s =>
          (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers) ⦄ := by
  intro v i hi hv
  unfold delta.xfers_out_loop
  simp only []
  split
  · have hlt : i.val < ss.val.length := by scalar_tac
    step as ⟨s, hs⟩
    step with xfers_of_spec params entropy slot e t r f ns accs hacc s as ⟨w, hw⟩
    have htake : ss.val.take (i.val + 1) = ss.val.take i.val ++ [s] := by
      rw [List.take_succ_eq_append_getElem hlt, ← hs]
    have hlen : v.length + (alloc.vec.Vec.deref w).length ≤ Usize.max := by
      have h1 := congrArg List.length hv
      have h2 := congrArg List.length hw
      simp only [List.length_map] at h1 h2
      unfold XfersFit at hfit
      have : ((ss.val.take (i.val + 1)).flatMap fun s =>
          (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers).length ≤ Usize.max := by
        have hsplit : (ss.val.flatMap fun s => (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers).length =
            ((ss.val.take (i.val + 1)).flatMap fun s =>
              (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers).length +
            ((ss.val.drop (i.val + 1)).flatMap fun s =>
              (accJ params entropy slot e t r f (ns.map (·.val)) s.val).xfers).length := by
          conv_lhs => rw [← List.take_append_drop (i.val + 1) ss.val]
          rw [List.flatMap_append, List.length_append]
        omega
      rw [htake, List.flatMap_append, List.length_append] at this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      have hwl : (alloc.vec.Vec.deref w).length = w.val.length := by
        simp [alloc.vec.Vec.deref, Slice.length]
      have hvl : v.length = v.val.length := rfl
      omega
    step with append_xfers_spec v (alloc.vec.Vec.deref w) hlen as ⟨v1, hv1, _⟩
    step as ⟨i3, hi3⟩
    apply xfers_out_loop_spec hacc ss hfit v1 i3 (by scalar_tac)
    rw [hv1, hi3, htake, List.flatMap_append, ← hv]
    simp [alloc.vec.Vec.deref, hw]
  · simp only [WP.spec_ok]
    rw [hv, List.take_of_length_le (by scalar_tac)]
termination_by v i => ss.length - i.val
decreasing_by scalar_decr_tac

end

/-! ## $\mathbf{m}$, $\mathbf{n}$ and the merge -/

section
variable (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
  (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
  (ns : List U32) (accs : Slice delta.Outcome)

/-- $M(s)$ on jam-lean's side, from the `accJ` outcomes. -/
abbrev MJ (s : Nat) : Option JAM.ServiceAccount :=
  if (accJ params entropy slot e t r f (ns.map (·.val)) s).modified.contains s then
    (accJ params entropy slot e t r f (ns.map (·.val)) s).state.accounts.get? s
  else (accJ params entropy slot e t r f (ns.map (·.val))
    (JAM.effectiveSupervisor (accountsOf e.accounts) s)).state.accounts.get? s

theorem m_of_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e) (s : U32) :
    delta.m_of e accs s ⦃ o => o.map accountOf = MJ params entropy slot e t r f ns s.val ∧
      ∀ a, o = some a → AcctInv a ⦄ := by
  unfold delta.m_of
  step with modified_in_spec params entropy slot e t r f ns accs hacc s s as ⟨b, hb⟩
  split
  · rename_i hbt
    rw [hbt] at hb
    simp only [MJ, ← hb, ↓reduceIte]
    exact account_in_spec params entropy slot e t r f ns accs hacc he s s
  · rename_i hbf
    have hbf' : b = false := by simpa using hbf
    rw [hbf'] at hb
    simp only [MJ, ← hb, Bool.false_eq_true, ↓reduceIte]
    step with Refines.JamAccount.effective_supervisor_spec e.accounts s he.1.1 as ⟨u, hu⟩
    rw [← hu]
    exact account_in_spec params entropy slot e t r f ns accs hacc he u s

/-- One step of $\mathbf{m}$'s fold. -/
abbrev mStep (mm : JAM.Accounts) (s : Nat) : JAM.Accounts :=
  match MJ params entropy slot e t r f ns s with
  | some a => mm.insert s a
  | none => mm

theorem m_map_loop_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e)
    (h64 : 2 ^ 32 < Usize.max)
    (ds : Slice (jam_collections.Entry U32 jam_account.ServiceAccount)) :
    ∀ (m : jam_collections.SortedMap U32 jam_account.ServiceAccount) (k : Usize), k.val ≤ ds.length →
      AccountsInv m →
      delta.m_map_loop e.accounts e.staging e.auth_queue e.manager e.assigners e.delegator e.registrar
        e.always_acc accs ds m k ⦃ x =>
        accountsOf x = ((ds.val.drop k.val).map (·.key.val)).foldl
          (mStep params entropy slot e t r f ns) (accountsOf m) ∧ AccountsInv x ⦄ := by
  intro m k hk hm
  have heq : ctx.PartialState.mk e.accounts e.staging e.auth_queue e.manager e.assigners e.delegator
      e.registrar e.always_acc = e := rfl
  unfold delta.m_map_loop
  simp only [heq]
  split
  · have hlt : k.val < ds.val.length := by scalar_tac
    step as ⟨en, hen⟩
    have hdrop : (ds.val.drop k.val).map (·.key.val) = en.key.val :: (ds.val.drop (k.val + 1)).map (·.key.val) := by
      rw [List.drop_eq_getElem_cons hlt, ← hen]; rfl
    rw [hdrop, List.foldl_cons]
    step with m_of_spec params entropy slot e t r f ns accs hacc he en.key as ⟨o, ho, hoi⟩
    cases o with
    | none =>
      simp only [bind_ok]
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (m_map_loop_spec hacc he h64 ds m k1 (by scalar_tac) hm)
      intro x hx
      rw [hk1] at hx
      have : mStep params entropy slot e t r f ns (accountsOf m) en.key.val = accountsOf m := by
        simp only [mStep, ← ho, Option.map_none]
      rw [this]; exact hx
    | some a =>
      simp only []
      have hcapM : m.val.length < Usize.max := by
        have := Refines.JamAccumulate.Outer.mapInv_u32_length m hm.1; omega
      have hins := WP.spec_and
        (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines m en.key a hm.1 hcapM)
        (Refines.JamAccumulate.Outer.sortedMap_insert_vals_spec _ u32Nat u32_keyRefines m en.key a hm.1 hcapM)
      step with hins as ⟨m1, hm1, hm1i, hvals⟩
      step as ⟨k1, hk1⟩
      have hm1inv : AccountsInv m1 := ⟨hm1i, fun x hx => by
        rcases hvals x hx with h | h
        · exact hm.2 x h
        · rw [h]; exact hoi a rfl⟩
      apply WP.spec_mono (m_map_loop_spec hacc he h64 ds m1 k1 (by scalar_tac) hm1inv)
      intro x hx
      rw [hk1] at hx
      have : mStep params entropy slot e t r f ns (accountsOf m) en.key.val = accountsOf m1 := by
        simp only [mStep, ← ho, Option.map_some]
        exact hm1.symm
      rw [this]; exact hx
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show ds.val.length ≤ k.val by scalar_tac), hm]
termination_by m k => ds.length - k.val
decreasing_by all_goals scalar_decr_tac

theorem m_map_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e)
    (h64 : 2 ^ 32 < Usize.max) :
    delta.m_map e accs ⦃ x =>
      accountsOf x = (accountsOf e.accounts).keys.foldl (mStep params entropy slot e t r f ns) ∅ ∧
      AccountsInv x ⦄ := by
  unfold delta.m_map
  simp only [jam_collections.SortedMap.as_slice, bind_ok]
  step with sortedMap_empty_spec _ u32Nat accountOf as ⟨m, hm, hmi⟩
  have hm0 : m.val = [] := by
    have := sortedMap_toList u32Nat accountOf m hmi
    rw [hm] at this
    have hl := congrArg List.length this
    simp only [List.length_map, Std.ExtTreeMap.length_toList, Std.ExtTreeMap.size_empty] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  apply WP.spec_mono (m_map_loop_spec params entropy slot e t r f ns accs hacc he h64 _ m 0#usize (by simp)
    ⟨hmi, by simp [hm0]⟩)
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [hx.1, show accountsOf m = ∅ from hm]
  have hk : (accountsOf e.accounts).keys = e.accounts.val.map (·.key.val) := by
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys,
      show (accountsOf e.accounts).toList = e.accounts.val.map (entry u32Nat accountOf) from
        sortedMap_toList u32Nat accountOf e.accounts he.1.1]
    simp [entry, u32Nat]
  rw [hk]
  simp [alloc.vec.Vec.deref]

theorem new_accounts_loop_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e)
    (h64 : 2 ^ 32 < Usize.max) (ss : Slice U32) :
    ∀ (n : jam_collections.SortedMap U32 jam_account.ServiceAccount) (i : Usize), i.val ≤ ss.length →
      AccountsInv n →
      delta.new_accounts_loop e accs ss n i ⦃ x =>
        match x with
        | .Ok n' => ((ss.val.drop i.val).map fun s =>
              (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts).foldlM
              (fun n acc => Spec.Acc.collectStep (accountsOf e.accounts) n acc) (accountsOf n) =
            .ok (accountsOf n') ∧ AccountsInv n'
        | .Err err => ((ss.val.drop i.val).map fun s =>
              (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts).foldlM
              (fun n acc => Spec.Acc.collectStep (accountsOf e.accounts) n acc) (accountsOf n) =
            .error (accErrorOf err) ⦄ := by
  intro n i hi hn
  unfold delta.new_accounts_loop
  simp only []
  split
  · have hlt : i.val < ss.val.length := by scalar_tac
    step as ⟨s, hs⟩
    have hdrop : (ss.val.drop i.val).map (fun s =>
        (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts) =
        (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts ::
          (ss.val.drop (i.val + 1)).map (fun s =>
            (accJ params entropy slot e t r f (ns.map (·.val)) s.val).state.accounts) := by
      rw [List.drop_eq_getElem_cons hlt, ← hs]; rfl
    rw [hdrop, List.foldlM_cons]
    step with accounts_of_spec params entropy slot e t r f ns accs hacc he s as ⟨a, ha, hai⟩
    step with Refines.JamAccumulate.Outer.collect_step_spec e.accounts n a he.1.1 hn hai h64 as ⟨res, hres⟩
    rw [← ha]
    cases res with
    | Ok n2 =>
      obtain ⟨h1, h2⟩ := hres
      simp only [h1]
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (new_accounts_loop_spec hacc he h64 ss n2 i3 (by scalar_tac) h2)
      intro x hx
      rw [hi3] at hx
      cases x <;> simpa [Bind.bind, Except.bind] using hx
    | Err err =>
      simp only [WP.spec_ok, hres]
      rfl
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show ss.val.length ≤ i.val by scalar_tac), hn, pure, Except.pure]
termination_by n i => ss.length - i.val
decreasing_by scalar_decr_tac

theorem merge_new_loop_spec (h64 : 2 ^ 32 < Usize.max)
    (xs : Slice (jam_collections.Entry U32 jam_account.ServiceAccount)) (hxs : ∀ x ∈ xs.val, AcctInv x.value) :
    ∀ (m : jam_collections.SortedMap U32 jam_account.ServiceAccount) (k : Usize), k.val ≤ xs.length →
      AccountsInv m →
      delta.merge_new_loop m xs k ⦃ x =>
        accountsOf x = ((xs.val.drop k.val).map (entry u32Nat accountOf)).foldl
          (fun mm p => mm.insert p.1 p.2) (accountsOf m) ∧ AccountsInv x ⦄ := by
  intro m k hk hm
  unfold delta.merge_new_loop
  simp only []
  split
  · have hlt : k.val < xs.val.length := by scalar_tac
    step as ⟨en, hen⟩
    have hem : en ∈ xs.val := by rw [hen]; exact List.getElem_mem hlt
    have hdrop : (xs.val.drop k.val).map (entry u32Nat accountOf) =
        (en.key.val, accountOf en.value) :: (xs.val.drop (k.val + 1)).map (entry u32Nat accountOf) := by
      rw [List.drop_eq_getElem_cons hlt, ← hen]; rfl
    rw [hdrop, List.foldl_cons]
    have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone en.value = ok en.value :=
      cloneId_account en.value
    rw [hcl]; simp only [bind_ok]
    have hcapM : m.val.length < Usize.max := by
      have := Refines.JamAccumulate.Outer.mapInv_u32_length m hm.1; omega
    have hins := WP.spec_and
      (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines m en.key en.value hm.1 hcapM)
      (Refines.JamAccumulate.Outer.sortedMap_insert_vals_spec _ u32Nat u32_keyRefines m en.key en.value hm.1 hcapM)
    step with hins as ⟨m1, hm1, hm1i, hvals⟩
    step as ⟨k1, hk1⟩
    have hm1inv : AccountsInv m1 := ⟨hm1i, fun x hx => by
      rcases hvals x hx with h | h
      · exact hm.2 x h
      · rw [h]; exact hxs en hem⟩
    apply WP.spec_mono (merge_new_loop_spec h64 xs hxs m1 k1 (by scalar_tac) hm1inv)
    intro x hx
    rw [hk1] at hx
    rw [hx.1]
    exact ⟨by rw [show accountsOf m1 = _ from hm1]; rfl, hx.2⟩
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show xs.val.length ≤ k.val by scalar_tac), hm]
termination_by m k => xs.length - k.val
decreasing_by scalar_decr_tac

theorem merge_new_spec (h64 : 2 ^ 32 < Usize.max) (m n : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hm : AccountsInv m) (hn : AccountsInv n) :
    delta.merge_new m n ⦃ x =>
      accountsOf x = (accountsOf n).foldl (fun mm k a => mm.insert k a) (accountsOf m) ∧ AccountsInv x ⦄ := by
  unfold delta.merge_new
  simp only [jam_collections.SortedMap.as_slice, bind_ok]
  have hxv : (alloc.vec.Vec.deref n).val = n.val := by simp [alloc.vec.Vec.deref]
  apply WP.spec_mono (merge_new_loop_spec h64 _ (fun x hx => hn.2 x (by rw [← hxv]; exact hx)) m 0#usize
    (by simp) hm)
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [hx.1, Std.ExtTreeMap.foldl_eq_foldl_toList,
    show (accountsOf n).toList = n.val.map (entry u32Nat accountOf) from sortedMap_toList u32Nat accountOf n hn.1,
    hxv]
  simp

end

/-! ## The provisions union -/

theorem provOf_blob (x : ctx.Provision) : provOf x = (x.service.val, sbytes (alloc.vec.Vec.deref x.blob)) := by
  simp [provOf, bytes, sbytes, alloc.vec.Vec.deref]

theorem prov_insert_one_spec (p : alloc.vec.Vec ctx.Provision) (x : ctx.Provision) (hp : SetInv provOf p)
    (hcap : p.length < Usize.max) :
    delta.prov_insert_one p x ⦃ r =>
      sortedSet provOf r = (sortedSet provOf p).insert (provOf x) ∧ SetInv provOf r ∧ r.length ≤ p.length + 1 ⦄ := by
  unfold delta.prov_insert_one
  have hpv : (alloc.vec.Vec.deref p).val = p.val := by simp [alloc.vec.Vec.deref]
  step with Refines.JamAccumulate.prov_find_spec (alloc.vec.Vec.deref p) x.service (alloc.vec.Vec.deref x.blob)
    (by rw [hpv]; exact hp) as ⟨found, k, hres⟩
  rw [hpv, ← provOf_blob] at hres
  have hfc := Refines.JamAccumulate.found_iff_contains p (provOf x) (found, k) hp hres
  split
  · rename_i hft
    simp only [WP.spec_ok]
    refine ⟨?_, hp, by omega⟩
    apply Std.ExtTreeSet.ext_contains
    intro y
    rw [Std.ExtTreeSet.contains_insert]
    by_cases hy : compare (provOf x) y = .eq
    · have := Std.LawfulEqCmp.eq_of_compare hy
      subst this
      simp only [hy, beq_self_eq_true, Bool.true_or]
      rw [← hfc]; exact hft
    · simp [hy]
  · rename_i hff
    have hff' : found = false := by simpa using hff
    have hcl : ctx.Provision.Insts.CoreCloneClone.clone x = ok x := cloneId_provision x
    rw [hcl]; simp only [bind_ok]
    have hk : k.val ≤ p.val.length := by
      unfold Found at hres; simp only [hff', Bool.false_eq_true, ↓reduceIte] at hres; exact hres.1
    split
    · rename_i hkl
      step with alloc.vec.Vec.push_spec p x hcap as ⟨v, hv⟩
      have hkv : k.val = p.val.length := by have := congrArg UScalar.val hkl; simpa using this
      obtain ⟨h1, h2⟩ := Refines.JamAccumulate.prov_insert p x (found, k) hp hres hff' v (by
        rw [hv, hkv]; simp)
      exact ⟨h1, h2, by simp [alloc.vec.Vec.length, hv]⟩
    · rename_i hkl
      have hklt : k.val < p.val.length := by
        have : k.val ≠ p.val.length := fun e => hkl (UScalar.eq_of_val_eq (by simpa using e))
        omega
      step with alloc.vec.Vec.insert_spec p k x (by simpa using hklt) hcap as ⟨v, hv⟩
      obtain ⟨h1, h2⟩ := Refines.JamAccumulate.prov_insert p x (found, k) hp hres hff' v (by
        rw [hv, insertIdx_eq_take_drop _ _ _ hk])
      exact ⟨h1, h2, by simp [alloc.vec.Vec.length, hv, List.length_insertIdx_of_le_length hk]⟩

theorem prov_union_loop_spec (q : Slice ctx.Provision) :
    ∀ (p : alloc.vec.Vec ctx.Provision) (k : Usize), k.val ≤ q.length → SetInv provOf p →
      p.length + (q.length - k.val) < Usize.max →
      delta.prov_union_loop q p k ⦃ r =>
        (∀ y, (sortedSet provOf r).contains y = ((sortedSet provOf p).contains y ||
          ((q.val.drop k.val).map provOf).contains y)) ∧
        SetInv provOf r ∧ r.length ≤ p.length + (q.length - k.val) ⦄ := by
  intro p k hk hp hcap
  unfold delta.prov_union_loop
  simp only []
  split
  · have hlt : k.val < q.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step with prov_insert_one_spec p x hp (by scalar_tac) as ⟨p2, hp2, hp2i, hp2l⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (prov_union_loop_spec q p2 k1 (by scalar_tac) hp2i (by scalar_tac))
    intro r hr
    refine ⟨fun y => ?_, hr.2.1, by scalar_tac⟩
    rw [hr.1 y, hp2, Std.ExtTreeSet.contains_insert, hk1, List.drop_eq_getElem_cons hlt (l := q.val), ← hx]
    by_cases hy : compare (provOf x) y = .eq
    · have := Std.LawfulEqCmp.eq_of_compare hy
      subst this
      simp
    · have hne : provOf x ≠ y := fun e => hy (by rw [e]; exact Std.ReflCmp.compare_self)
      have hc : (compare (provOf x) y == .eq) = false := by simpa using hy
      have hb1 : (y == provOf x) = false := by simpa using Ne.symm hne
      have hb2 : (provOf x == y) = false := by simpa using hne
      simp only [hc, Bool.false_or, List.map_cons, List.contains_cons, hb1, hb2]
  · simp only [WP.spec_ok]
    refine ⟨fun y => ?_, hp, by scalar_tac⟩
    simp [List.drop_eq_nil_of_le (show q.val.length ≤ k.val by scalar_tac)]
termination_by p k => q.length - k.val
decreasing_by scalar_decr_tac

section
variable (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
  (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
  (ns : List U32) (accs : Slice delta.Outcome)

theorem provisions_of_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (s : U32) :
    delta.provisions_of accs s ⦃ q =>
      sortedSet provOf q = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).provisions ∧
      SetInv provOf q ⦄ := by
  unfold delta.provisions_of
  step with acc_ref_spec params entropy slot e t r f ns accs hacc s as ⟨o, h1, h2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok, h2 rfl, Spec.Acc.noOut]
    exact ⟨by simp [sortedSet, alloc.vec.Vec.new], by simp [SetInv, Spec.Collections.Asc, alloc.vec.Vec.new]⟩
  | some x =>
    have hx := h1 x rfl
    have hc : alloc.vec.CloneVec.clone ctx.Provision.Insts.CoreCloneClone x.provisions = ok x.provisions :=
      cloneId_vec cloneId_provision x.provisions
    simp only [hc, WP.spec_ok, ← hx.1]
    exact ⟨rfl, hx.2.2.2⟩

theorem setInv_length_size (q : alloc.vec.Vec ctx.Provision) (h : SetInv provOf q) :
    q.val.length = (sortedSet provOf q).size := by
  rw [← Std.ExtTreeSet.length_toList, sortedSet_toList provOf q h, List.length_map]

/-- The provision count of the accumulated services from `ss` on. -/
abbrev provCount (ss : List U32) : Nat :=
  (ss.map fun s => (accJ params entropy slot e t r f (ns.map (·.val)) s.val).provisions.size).sum

theorem provisions_union_loop_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (ss : Slice U32) :
    ∀ (p : alloc.vec.Vec ctx.Provision) (i : Usize), i.val ≤ ss.length → SetInv provOf p →
      p.length + provCount params entropy slot e t r f ns (ss.val.drop i.val) < Usize.max →
      delta.provisions_union_loop accs ss p i ⦃ x =>
        (∀ y, (sortedSet provOf x).contains y = ((sortedSet provOf p).contains y ||
          (ss.val.drop i.val).any fun s =>
            (accJ params entropy slot e t r f (ns.map (·.val)) s.val).provisions.contains y)) ∧
        SetInv provOf x ⦄ := by
  intro p i hi hp hcap
  unfold delta.provisions_union_loop
  simp only []
  split
  · have hlt : i.val < ss.val.length := by scalar_tac
    step as ⟨s, hs⟩
    have hdrop : ss.val.drop i.val = s :: ss.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt, ← hs]
    rw [hdrop] at hcap ⊢
    simp only [provCount, List.map_cons, List.sum_cons] at hcap
    step with provisions_of_spec params entropy slot e t r f ns accs hacc s as ⟨q, hq, hqi⟩
    have hql : q.val.length = (accJ params entropy slot e t r f (ns.map (·.val)) s.val).provisions.size := by
      rw [setInv_length_size q hqi, hq]
    have hqv : (alloc.vec.Vec.deref q).val = q.val := by simp [alloc.vec.Vec.deref]
    step with prov_union_loop_spec (alloc.vec.Vec.deref q) p 0#usize (by simp) hp (by
      simp only [Slice.length, hqv, hql]; simp [alloc.vec.Vec.length] at hcap ⊢; omega) as ⟨p1, hp1, hp1i, hp1l⟩
    step as ⟨i3, hi3⟩
    have hp1l' : p1.val.length ≤ p.val.length +
        (accJ params entropy slot e t r f (ns.map (·.val)) s.val).provisions.size := by
      have h := hp1l
      simp only [alloc.vec.Vec.length, Slice.length, hqv, hql] at h
      simpa using h
    have hcap' : p.val.length + ((accJ params entropy slot e t r f (ns.map (·.val)) s.val).provisions.size +
        provCount params entropy slot e t r f ns (ss.val.drop (i.val + 1))) < Usize.max := hcap
    apply WP.spec_mono (provisions_union_loop_spec hacc ss p1 i3 (by scalar_tac) hp1i (by
      rw [hi3]
      show p1.val.length + provCount params entropy slot e t r f ns (ss.val.drop (i.val + 1)) < Usize.max
      omega))
    intro x hx
    refine ⟨fun y => ?_, hx.2⟩
    rw [hx.1 y, hi3, hp1 y]
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, hqv, List.any_cons]
    rw [show (q.val.map provOf).contains y = (sortedSet provOf q).contains y by
      simp [sortedSet, Std.ExtTreeSet.contains_ofList], hq]
    simp only [Bool.or_assoc]
  · simp only [WP.spec_ok]
    refine ⟨fun y => ?_, hp⟩
    simp [List.drop_eq_nil_of_le (show ss.val.length ≤ i.val by scalar_tac)]
termination_by p i => ss.length - i.val
decreasing_by scalar_decr_tac

end

/-! ## The privileges, staging set and queue -/

section
variable (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
  (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
  (ns : List U32) (accs : Slice delta.Outcome)

/-- Core `c`'s assigner after Δ* (jam-lean's `assigners` entry). -/
abbrev asgJ (c : Nat) : Nat :=
  let o := (partialStateOf e).assigners.getD c 0
  JAM.pick o ((accJ params entropy slot e t r f (ns.map (·.val)) (partialStateOf e).manager).state.assigners.getD c 0)
    ((accJ params entropy slot e t r f (ns.map (·.val)) o).state.assigners.getD c 0)

/-- Core `c`'s authorizer queue after Δ*. -/
abbrev queueJ (c : Nat) : List (List UInt8) :=
  (accJ params entropy slot e t r f (ns.map (·.val)) ((partialStateOf e).assigners.getD c 0)).state.authQueue.getD c []

theorem privileged_state_loop0_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) :
    ∀ (a : alloc.vec.Vec U32) (c : Usize), c.val ≤ e.assigners.length → a.length ≤ c.val →
      delta.privileged_state_loop0 e accs a c ⦃ x =>
        x = (e.accounts, e.staging, e.auth_queue, e.manager, e.assigners, e.delegator, e.registrar,
          e.always_acc, x.2.2.2.2.2.2.2.2) ∧
        x.2.2.2.2.2.2.2.2.val.map (·.val) = a.val.map (·.val) ++
          (List.range' c.val (e.assigners.length - c.val)).map (asgJ params entropy slot e t r f ns) ⦄ := by
  intro a c hc ha
  unfold delta.privileged_state_loop0
  simp only []
  split
  · have hlt : c.val < e.assigners.val.length := by scalar_tac
    step as ⟨o, ho⟩
    step with assigner_in_spec params entropy slot e t r f ns accs hacc e.manager c as ⟨a1, ha1⟩
    step with assigner_in_spec params entropy slot e t r f ns accs hacc o c as ⟨a2, ha2⟩
    step with Refines.JamAccumulate.Outer.pick_spec o a1 a2 as ⟨i1, hi1⟩
    step with alloc.vec.Vec.push_spec a i1 (by have := e.assigners.property; scalar_tac) as ⟨a3, ha3⟩
    step as ⟨c1, hc1⟩
    apply WP.spec_mono (privileged_state_loop0_spec hacc a3 c1 (by scalar_tac)
      (by simp [alloc.vec.Vec.length, ha3]; scalar_tac))
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [hx.2, ha3, hc1]
    have hl' : c.val < e.assigners.length := hlt
    have hr : List.range' c.val (e.assigners.length - c.val) =
        c.val :: List.range' (c.val + 1) (e.assigners.length - (c.val + 1)) := by
      rw [show e.assigners.length - c.val = (e.assigners.length - (c.val + 1)) + 1 by omega]
      rfl
    rw [hr]
    have hov : (partialStateOf e).assigners.getD c.val 0 = o.val := by
      simp only [partialStateOf, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem hlt, ← ho]; rfl
    have hasg : asgJ params entropy slot e t r f ns c.val = i1.val := by
      show JAM.pick ((partialStateOf e).assigners.getD c.val 0) _ _ = _
      rw [hov, hi1, ha1, ha2]
      rfl
    simp only [List.map_append, List.map_cons, List.map_nil, hasg, List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    refine ⟨by first | rfl | trivial, ?_⟩
    rw [show e.assigners.length - c.val = 0 by scalar_tac]; simp
termination_by a c => e.assigners.length - c.val
decreasing_by scalar_decr_tac

theorem privileged_state_loop1_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) :
    ∀ (q : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 32#usize))) (c : Usize),
      c.val ≤ e.auth_queue.length → q.length ≤ c.val →
      delta.privileged_state_loop1 e.accounts e.staging e.auth_queue e.manager e.assigners e.delegator
        e.registrar e.always_acc accs q c ⦃ v =>
        v.val.map (fun x => x.val.map octetsOf) = q.val.map (fun x => x.val.map octetsOf) ++
          (List.range' c.val (e.auth_queue.length - c.val)).map (queueJ params entropy slot e t r f ns) ⦄ := by
  intro q c hc hq
  unfold delta.privileged_state_loop1
  simp only []
  split
  · have hlt : c.val < e.auth_queue.val.length := by scalar_tac
    have hE : ctx.PartialState.mk e.accounts e.staging e.auth_queue e.manager e.assigners e.delegator
        e.registrar e.always_acc = e := rfl
    simp only [hE, lift, bind_ok]
    step with Refines.JamAccumulate.get_or_zero_spec _ _ as ⟨o, ho⟩
    step with queue_in_spec params entropy slot e t r f ns accs hacc o c as ⟨v3, hv3⟩
    step with alloc.vec.Vec.push_spec q v3 (by have := e.auth_queue.property; scalar_tac) as ⟨q3, hq3⟩
    step as ⟨c1, hc1⟩
    apply WP.spec_mono (privileged_state_loop1_spec hacc q3 c1 (by scalar_tac)
      (by have : q3.val.length = q.val.length + 1 := by rw [hq3]; simp
          simp only [alloc.vec.Vec.length] at *; scalar_tac))
    intro x hx
    rw [hx, hq3, hc1]
    have hr : List.range' c.val (e.auth_queue.length - c.val) =
        c.val :: List.range' (c.val + 1) (e.auth_queue.length - (c.val + 1)) := by
      rw [show e.auth_queue.length - c.val = (e.auth_queue.length - (c.val + 1)) + 1 by
        simp only [alloc.vec.Vec.length] at *; omega]
      rfl
    rw [hr]
    have hov : (partialStateOf e).assigners.getD c.val 0 = o.val := by
      rw [ho, usize_to_u64]; simp [partialStateOf, alloc.vec.Vec.deref]
    have hqj : queueJ params entropy slot e t r f ns c.val = v3.val.map octetsOf := by
      show (accJ params entropy slot e t r f (ns.map (·.val))
        ((partialStateOf e).assigners.getD c.val 0)).state.authQueue.getD c.val [] = _
      rw [hov, hv3]
    simp only [List.map_append, List.map_cons, List.map_nil, hqj, List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [show e.auth_queue.length - c.val = 0 by scalar_tac]; simp
termination_by q c => e.auth_queue.length - c.val
decreasing_by scalar_decr_tac

/-- Δ*'s merged state with accounts `a`, from the outcomes `accJ` (jam-lean's `parState` fields). -/
abbrev privJ (a : JAM.Accounts) : JAM.PartialState :=
  let acc := accJ params entropy slot e t r f (ns.map (·.val))
  let E := partialStateOf e
  let eStar := (acc E.manager).state
  { accounts := a, staging := (acc E.delegator).state.staging,
    authQueue := (List.range E.authQueue.length).map (queueJ params entropy slot e t r f ns),
    manager := eStar.manager,
    assigners := (List.range E.assigners.length).map (asgJ params entropy slot e t r f ns),
    delegator := JAM.pick E.delegator eStar.delegator (acc E.delegator).state.delegator,
    registrar := JAM.pick E.registrar eStar.registrar (acc E.registrar).state.registrar,
    alwaysAcc := eStar.alwaysAcc }

theorem privileged_state_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e)
    (accounts : jam_collections.SortedMap U32 jam_account.ServiceAccount) :
    delta.privileged_state e accs accounts ⦃ x =>
      partialStateOf x = privJ params entropy slot e t r f ns (accountsOf accounts) ∧
      x.accounts = accounts ∧ MapInv u32Nat x.always_acc ⦄ := by
  unfold delta.privileged_state
  step with privileged_state_loop0_spec params entropy slot e t r f ns accs hacc (alloc.vec.Vec.new U32) 0#usize
    (by simp) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length])
    as ⟨sm, v, v1, i, v2, i1, i2, sm1, asg, h1, h2, h3, h4, h5, h6, h7, h8, hasg⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8
  have hE : ctx.PartialState.mk e.accounts e.staging e.auth_queue e.manager e.assigners e.delegator
      e.registrar e.always_acc = e := rfl
  simp only [hE]
  step with privileged_state_loop1_spec params entropy slot e t r f ns accs hacc
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]) as ⟨q, hq⟩
  step with privileges_in_spec params entropy slot e t r f ns accs hacc e.manager as ⟨mS, vS, rS, hm1, hm2, hm3⟩
  step with privileges_in_spec params entropy slot e t r f ns accs hacc e.delegator as ⟨_x1, vV, _x2, _hv1, hv2, _hv3⟩
  step with privileges_in_spec params entropy slot e t r f ns accs hacc e.registrar as ⟨_y1, _y2, rR, _hr1, _hr2, hr3⟩
  step with staging_in_spec params entropy slot e t r f ns accs hacc e.delegator as ⟨st, hst⟩
  step with Refines.JamAccumulate.Outer.pick_spec e.delegator vS vV as ⟨d, hd⟩
  step with Refines.JamAccumulate.Outer.pick_spec e.registrar rS rR as ⟨g, hg⟩
  step with always_in_spec params entropy slot e t r f ns accs hacc he e.manager as ⟨aa, haa, haa'⟩
  refine ⟨?_, haa'⟩
  rw [show (alloc.vec.Vec.new U32).val = [] from rfl] at hasg
  rw [show (alloc.vec.Vec.new (alloc.vec.Vec (Std.Array U8 32#usize))).val = [] from rfl] at hq
  simp only [List.map_nil, List.nil_append, Nat.sub_zero] at hasg hq
  simp only [partialStateOf, privJ, hst, hm1, haa, hd, hg, hv2, hm2, hr3, hm3, hq, hasg,
    List.range_eq_range', List.length_map]

end

/-! ## $\mathbf{s}$ and the needed services -/

/-- Inserting into a set of `u32`s, by membership. -/
theorem set_ins_spec (h64 : 2 ^ 32 < Usize.max) (s : jam_collections.SortedSet U32) (k : U32)
    (h : SetInv u32Nat s) :
    jam_collections.SortedSet.insert jam_collections.U32.Insts.Jam_collectionsKey s k ⦃ s' =>
      SetInv u32Nat s' ∧ ∀ x, x ∈ s'.val.map u32Nat ↔ x = k.val ∨ x ∈ s.val.map u32Nat ⦄ := by
  apply WP.spec_mono (sortedSet_insert_spec _ u32Nat u32_keyRefines s k h
    (by have := sortedSet_u32_length s h; omega))
  intro s' ⟨hs, hi⟩
  refine ⟨hi, fun x => ?_⟩
  have hm : ∀ (s : jam_collections.SortedSet U32), x ∈ s.val.map u32Nat ↔ x ∈ sortedSet u32Nat s := by
    intro s; rw [sortedSet, Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]
  rw [hm, hm, hs, Std.ExtTreeSet.mem_insert]
  constructor
  · rintro (hc | h)
    · exact Or.inl (Std.LawfulEqCmp.eq_of_compare hc).symm
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl Std.ReflCmp.compare_self
    · exact Or.inr h

theorem drop_cons_getElem {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]

theorem add_report_services_loop_spec (h64 : 2 ^ 32 < Usize.max) (w : jam_codec.WorkReport) :
    ∀ (ss : jam_collections.SortedSet U32) (j : Usize), j.val ≤ w.digests.length → SetInv u32Nat ss →
      delta.add_report_services_loop w ss j ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ ss.val.map u32Nat ∨ x ∈ (w.digests.val.drop j.val).map (·.service.val) ⦄ := by
  intro ss j hj hs
  unfold delta.add_report_services_loop
  simp only []
  split
  · have hlt : j.val < w.digests.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step with set_ins_spec h64 ss d.service hs as ⟨s1, hs1, hm1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (add_report_services_loop_spec h64 w s1 j1 (by scalar_tac) hs1)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun y => ?_⟩
    rw [hxm, hm1, drop_cons_getElem _ _ hlt, hj1, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by ss j => w.digests.length - j.val
decreasing_by scalar_decr_tac

theorem services_loop0_spec (h64 : 2 ^ 32 < Usize.max) (r : Slice jam_codec.WorkReport) :
    ∀ (ss : jam_collections.SortedSet U32) (i : Usize), i.val ≤ r.length → SetInv u32Nat ss →
      delta.services_loop0 r ss i ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ ss.val.map u32Nat ∨
          x ∈ (r.val.drop i.val).flatMap (fun w => w.digests.val.map (·.service.val)) ⦄ := by
  intro ss i hi hs
  unfold delta.services_loop0
  simp only []
  split
  · have hlt : i.val < r.val.length := by scalar_tac
    step as ⟨w, hw⟩
    unfold delta.add_report_services
    step with add_report_services_loop_spec h64 w ss 0#usize (by simp) hs as ⟨s1, hs1, hm1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (services_loop0_spec h64 r s1 i2 (by scalar_tac) hs1)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun y => ?_⟩
    rw [hxm, hm1, drop_cons_getElem _ _ hlt, hi2, ← hw]
    simp only [List.flatMap_cons, List.mem_append, List.drop_zero]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by ss i => r.length - i.val
decreasing_by scalar_decr_tac

theorem services_loop1_spec (h64 : 2 ^ 32 < Usize.max) (fs : Slice (jam_collections.Entry U32 U64)) :
    ∀ (ss : jam_collections.SortedSet U32) (k : Usize), k.val ≤ fs.length → SetInv u32Nat ss →
      delta.services_loop1 ss fs k ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ ss.val.map u32Nat ∨ x ∈ (fs.val.drop k.val).map (·.key.val) ⦄ := by
  intro ss k hk hs
  unfold delta.services_loop1
  simp only []
  split
  · have hlt : k.val < fs.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step with set_ins_spec h64 ss d.key hs as ⟨s1, hs1, hm1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (services_loop1_spec h64 fs s1 k1 (by scalar_tac) hs1)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun y => ?_⟩
    rw [hxm, hm1, drop_cons_getElem _ _ hlt, hk1, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by ss k => fs.length - k.val
decreasing_by scalar_decr_tac

theorem services_loop2_spec (h64 : 2 ^ 32 < Usize.max) (t : Slice jam_work.DeferredTransfer) :
    ∀ (ss : jam_collections.SortedSet U32) (k : Usize), k.val ≤ t.length → SetInv u32Nat ss →
      delta.services_loop2 t ss k ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ ss.val.map u32Nat ∨ x ∈ (t.val.drop k.val).map (·.dest.val) ⦄ := by
  intro ss k hk hs
  unfold delta.services_loop2
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step with set_ins_spec h64 ss d.dest hs as ⟨s1, hs1, hm1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (services_loop2_spec h64 t s1 k1 (by scalar_tac) hs1)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun y => ?_⟩
    rw [hxm, hm1, drop_cons_getElem _ _ hlt, hk1, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by ss k => t.length - k.val
decreasing_by scalar_decr_tac

theorem set_asc_lt (s : jam_collections.SortedSet U32) (h : SetInv u32Nat s) :
    (s.val.map (·.val)).Pairwise (· < ·) := by
  unfold SetInv Spec.Collections.Asc at h
  refine h.imp ?_
  intro a b hab; exact Nat.compare_eq_lt.mp hab

theorem services_spec (h64 : 2 ^ 32 < Usize.max) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64) (hf : MapInv u32Nat f) :
    delta.services t r f ⦃ s =>
      SetInv u32Nat s ∧
      Spec.Acc.ssOf (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) =
        s.val.map (·.val) ⦄ := by
  unfold delta.services
  simp only [jam_collections.SortedSet.empty, bind_ok]
  have hs0 : SetInv u32Nat (alloc.vec.Vec.new U32) := by simp [SetInv, Spec.Collections.Asc, alloc.vec.Vec.new]
  step with services_loop0_spec h64 r _ 0#usize (by simp) hs0 as ⟨s1, hs1, hm1⟩
  step with sortedMap_as_slice_spec _ u32Nat (·.val) f hf as ⟨fs, hfs⟩
  step with services_loop1_spec h64 fs s1 0#usize (by simp) hs1 as ⟨s2, hs2, hm2⟩
  apply WP.spec_mono (services_loop2_spec h64 t s2 0#usize (by simp) hs2)
  intro x ⟨hx, hm3⟩
  refine ⟨hx, Spec.Acc.ssOf_eq_of _ _ _ _ (set_asc_lt x hx) ?_⟩
  intro y
  have hk : (sortedMap u32Nat (·.val) f).keys = fs.val.map (·.key.val) := by
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, ← hfs]
    simp [entry, u32Nat]
  have hv0 : (alloc.vec.Vec.new U32).val = [] := rfl
  have hu : ∀ (s : jam_collections.SortedSet U32), y ∈ s.val.map (·.val) ↔ y ∈ s.val.map u32Nat := by
    intro s; rfl
  rw [hu, hm3, hm2, hm1, hv0]
  simp only [Spec.Acc.ssSrc, List.mem_append, hk, List.drop_zero, List.map_nil, List.not_mem_nil, false_or]
  have hwd : ∀ w, ((workReport w).digests.map (·.service)) = w.digests.val.map (·.service.val) := by
    intro w; simp [workReport, workDigest]
  have htd : (t.val.map transferOf).map (·.dest) = t.val.map (·.dest.val) := by
    simp [transferOf]
  rw [htd, List.flatMap_map]
  simp only [hwd]
  rw [show (↑(0#usize) : Nat) = 0 from rfl, List.drop_zero]

theorem needed_loop0_spec (h64 : 2 ^ 32 < Usize.max) (ss : Slice U32)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : MapInv u32Nat d) :
    ∀ (n : jam_collections.SortedSet U32) (i : Usize), i.val ≤ ss.length → SetInv u32Nat n →
      delta.needed_loop0 ss d n i ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ n.val.map u32Nat ∨ x ∈ (ss.val.drop i.val).map (·.val) ∨
          x ∈ (ss.val.drop i.val).map (fun k => JAM.effectiveSupervisor (accountsOf d) k.val) ⦄ := by
  intro n i hi hs
  unfold delta.needed_loop0
  simp only []
  split
  · have hlt : i.val < ss.val.length := by scalar_tac
    step as ⟨k, hk⟩
    step with set_ins_spec h64 n k hs as ⟨n1, hn1, hm1⟩
    step with Refines.JamAccount.effective_supervisor_spec d k hd as ⟨k2, hk2⟩
    step with set_ins_spec h64 n1 k2 hn1 as ⟨n2, hn2, hm2⟩
    step as ⟨i4, hi4⟩
    apply WP.spec_mono (needed_loop0_spec h64 ss d hd n2 i4 (by scalar_tac) hn2)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun y => ?_⟩
    rw [hxm, hm2, hm1, drop_cons_getElem _ _ hlt, hi4, ← hk, hk2]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by n i => ss.length - i.val
decreasing_by scalar_decr_tac

theorem needed_loop1_spec (h64 : 2 ^ 32 < Usize.max)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : MapInv u32Nat d)
    (ds : Slice (jam_collections.Entry U32 jam_account.ServiceAccount)) :
    ∀ (n : jam_collections.SortedSet U32) (k : Usize), k.val ≤ ds.length → SetInv u32Nat n →
      delta.needed_loop1 d n ds k ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ n.val.map u32Nat ∨
          x ∈ (ds.val.drop k.val).map (fun e => JAM.effectiveSupervisor (accountsOf d) e.key.val) ⦄ := by
  intro n k hk hs
  unfold delta.needed_loop1
  simp only []
  split
  · have hlt : k.val < ds.val.length := by scalar_tac
    step as ⟨y, hy⟩
    step with Refines.JamAccount.effective_supervisor_spec d y.key hd as ⟨k2, hk2⟩
    step with set_ins_spec h64 n k2 hs as ⟨n1, hn1, hm1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (needed_loop1_spec h64 d hd ds n1 k1 (by scalar_tac) hn1)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun z => ?_⟩
    rw [hxm, hm1, drop_cons_getElem _ _ hlt, hk1, ← hy, hk2]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by n k => ds.length - k.val
decreasing_by scalar_decr_tac

theorem needed_loop2_spec (h64 : 2 ^ 32 < Usize.max) (v : alloc.vec.Vec U32) :
    ∀ (n : jam_collections.SortedSet U32) (c : Usize), c.val ≤ v.length → SetInv u32Nat n →
      delta.needed_loop2 v n c ⦃ s' => SetInv u32Nat s' ∧
        ∀ x, x ∈ s'.val.map u32Nat ↔ x ∈ n.val.map u32Nat ∨ x ∈ (v.val.drop c.val).map (·.val) ⦄ := by
  intro n c hc hs
  unfold delta.needed_loop2
  simp only []
  split
  · have hlt : c.val < v.val.length := by scalar_tac
    step as ⟨k, hk⟩
    step with set_ins_spec h64 n k hs as ⟨n1, hn1, hm1⟩
    step as ⟨c1, hc1⟩
    apply WP.spec_mono (needed_loop2_spec h64 v n1 c1 (by scalar_tac) hn1)
    intro x ⟨hx, hxm⟩
    refine ⟨hx, fun y => ?_⟩
    rw [hxm, hm1, drop_cons_getElem _ _ hlt, hc1, ← hk]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    refine ⟨hs, fun y => ?_⟩
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by n c => v.length - c.val
decreasing_by scalar_decr_tac

theorem needed_spec (h64 : 2 ^ 32 < Usize.max) (e : ctx.PartialState) (he : StateInv e) (ss : Slice U32) :
    delta.needed e ss ⦃ n => SetInv u32Nat n ∧
      ∀ x, x ∈ n.val.map (·.val) ↔ x ∈ Spec.Acc.neededOf (partialStateOf e) (ss.val.map (·.val)) ⦄ := by
  unfold delta.needed
  simp only [jam_collections.SortedSet.empty, bind_ok]
  have hs0 : SetInv u32Nat (alloc.vec.Vec.new U32) := by simp [SetInv, Spec.Collections.Asc, alloc.vec.Vec.new]
  step with needed_loop0_spec h64 ss e.accounts he.1.1 _ 0#usize (by simp) hs0 as ⟨n1, hn1, hm1⟩
  step with sortedMap_as_slice_spec _ u32Nat accountOf e.accounts he.1.1 as ⟨ds, hds⟩
  step with needed_loop1_spec h64 e.accounts he.1.1 ds n1 0#usize (by simp) hn1 as ⟨n2, hn2, hm2⟩
  step with set_ins_spec h64 n2 e.manager hn2 as ⟨n3, hn3, hm3⟩
  step with set_ins_spec h64 n3 e.delegator hn3 as ⟨n4, hn4, hm4⟩
  step with set_ins_spec h64 n4 e.registrar hn4 as ⟨n5, hn5, hm5⟩
  apply WP.spec_mono (needed_loop2_spec h64 e.assigners n5 0#usize (by simp) hn5)
  intro x ⟨hx, hm6⟩
  refine ⟨hx, fun y => ?_⟩
  have hk : (accountsOf e.accounts).keys = ds.val.map (·.key.val) := by
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys,
      show (accountsOf e.accounts).toList = ds.val.map (entry u32Nat accountOf) from
        hds.symm]
    simp [entry, u32Nat]
  have hv0 : (alloc.vec.Vec.new U32).val = [] := rfl
  have hu : ∀ (s : jam_collections.SortedSet U32), y ∈ s.val.map (·.val) ↔ y ∈ s.val.map u32Nat := by
    intro s; rfl
  rw [hu, hm6, hm5, hm4, hm3, hm2, hm1, hv0]
  simp only [Spec.Acc.neededOf, List.mem_eraseDups, List.mem_append, partialStateOf, hk, List.map_map,
    show (↑(0#usize) : Nat) = 0 from rfl, List.drop_zero, List.map_nil, List.not_mem_nil, false_or,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  simp only [Function.comp_def]
  tauto

/-! ## $\mathbf{n}$ and the provisions union, top level -/

theorem foldl_union_contains {α β : Type} [Ord β] [Std.TransOrd β] [Std.LawfulEqOrd β]
    (F : α → Std.ExtTreeSet β) :
    ∀ (L : List α) (P : Std.ExtTreeSet β) (y : β),
      (L.foldl (fun p s => p.union (F s)) P).contains y = (P.contains y || L.any fun s => (F s).contains y)
  | [], P, y => by simp
  | a :: xs, P, y => by
    rw [List.foldl_cons, foldl_union_contains F xs, show P.union (F a) = P ∪ F a from rfl,
      Std.ExtTreeSet.contains_union, List.any_cons, Bool.or_assoc]

section
variable (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState)
  (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64)
  (ns : List U32) (accs : Slice delta.Outcome)

theorem provisions_union_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (ss : Slice U32)
    (hcap : provCount params entropy slot e t r f ns ss.val < Usize.max) :
    delta.provisions_union accs ss ⦃ x =>
      sortedSet provOf x = (ss.val.map (·.val)).foldl
        (fun p s => p.union (accJ params entropy slot e t r f (ns.map (·.val)) s).provisions) ∅ ∧
      SetInv provOf x ⦄ := by
  unfold delta.provisions_union
  have hp0 : SetInv provOf (alloc.vec.Vec.new ctx.Provision) := by
    simp [SetInv, Spec.Collections.Asc, alloc.vec.Vec.new]
  apply WP.spec_mono (provisions_union_loop_spec params entropy slot e t r f ns accs hacc ss _ 0#usize
    (by simp) hp0 (by simpa [alloc.vec.Vec.new, alloc.vec.Vec.length] using hcap))
  intro x ⟨hx, hxi⟩
  refine ⟨Std.ExtTreeSet.ext_contains (fun y => ?_), hxi⟩
  rw [hx y, foldl_union_contains]
  simp [sortedSet, alloc.vec.Vec.new, List.any_map, Function.comp_def]

theorem new_accounts_spec (hacc : AccsOK params entropy slot e t r f ns accs.val) (he : StateInv e)
    (h64 : 2 ^ 32 < Usize.max) (ss : Slice U32) :
    delta.new_accounts e accs ss ⦃ x =>
      match x with
      | .Ok n => JAM.collectNew (accountsOf e.accounts) ((ss.val.map (·.val)).map fun s =>
            (accJ params entropy slot e t r f (ns.map (·.val)) s).state.accounts) = .ok (accountsOf n) ∧
          AccountsInv n
      | .Err err => JAM.collectNew (accountsOf e.accounts) ((ss.val.map (·.val)).map fun s =>
            (accJ params entropy slot e t r f (ns.map (·.val)) s).state.accounts) = .error (accErrorOf err) ⦄ := by
  unfold delta.new_accounts
  step with sortedMap_empty_spec _ u32Nat accountOf as ⟨n, hn, hni⟩
  have hn0 : n.val = [] := by
    have := sortedMap_toList u32Nat accountOf n hni
    rw [hn] at this
    have hl := congrArg List.length this
    simp only [List.length_map, Std.ExtTreeMap.length_toList, Std.ExtTreeMap.size_empty] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  apply WP.spec_mono (new_accounts_loop_spec params entropy slot e t r f ns accs hacc he h64 ss n 0#usize
    (by simp) ⟨hni, by simp [hn0]⟩)
  intro x hx
  rw [Spec.Acc.collectNew_eq, List.map_map]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hx
  rw [show accountsOf n = ∅ from hn] at hx
  simp only [Function.comp_def]
  exact hx

end

end Refines.JamAccumulate.Delta