import Spec.JamAccumulate.Dispatch
import Spec.JamAccumulate.DispatchEq
import JAM.Theorems.HostGas

/-! # What each host call costs, against what it adds

* `dispatch_gas_le`: $F$ never adds gas.
* `dispatch_lists`: $575 \cdot |x_\mathbf{t}| + 3980 \cdot |x_\mathbf{p}| + \varrho$ never grows: a deferred
  transfer is appended only by a committed `transfer` ($\mathsf{M}_T = 575$ charged at least) and a
  provision is added only by a committed `provide` (at least 3980).
* `dispatch_entries`: an account's storage entries plus $\varrho / 2193$ never grow: an entry is
  added only by `write` (at least 2442), `solicit` (2193) and `new` (3855, the new account's one
  request). -/

namespace Spec.Acc

open JAM PVM AccHost

/-- $\mathsf{M}_\emptyset$-free form of jam-lean's `AccHost.dispatch_gas`. -/
theorem dispatch_gas_le (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    (dispatch env n gas ω μ c).gas ≤ gas :=
  AccHost.dispatch_gas env n gas ω μ c

/-- The entries of account `k` (0 if absent). -/
def entW (d : Accounts) (k : Nat) : Nat :=
  match d.get? k with
  | some a => a.entries.size
  | none => 0

/-- `X'` has $x$'s transfers and provisions, and each account at most `b` more entries. -/
def XFrame (X X' : Implications) (b : Nat) : Prop :=
  X'.xfers = X.xfers ∧ X'.provisions = X.provisions ∧
    ∀ k a', X'.state.accounts.get? k = some a' → a'.entries.size ≤ entW X.state.accounts k + b

/-- What a list of deferred transfers has cost at least: $\sum_{t} (\mathsf{M}_T + t_g)$, since
    `transfer` charges $\mathsf{M}_T + l$ exactly when it appends a transfer with gas $l$. -/
def xferW (l : List DeferredTransfer) : Nat := (l.map fun t => Constants.CgasT + t.gas).sum

/-- A host output against the context and gas it started from. -/
def Frame (c : AccCtx) (gas : Nat) (o : HostOut AccCtx) : Prop :=
  575 * o.ctx.1.xfers.length + 3980 * o.ctx.1.provisions.size + o.gas ≤
      575 * c.1.xfers.length + 3980 * c.1.provisions.size + gas ∧
    (∀ k a', o.ctx.1.state.accounts.get? k = some a' →
      a'.entries.size + o.gas / 2193 ≤ entW c.1.state.accounts k + gas / 2193) ∧
    xferW o.ctx.1.xfers + o.gas ≤ xferW c.1.xfers + gas

theorem entW_of {d : Accounts} {k : Nat} {a : ServiceAccount} (h : d.get? k = some a) :
    entW d k = a.entries.size := by
  unfold entW; rw [h]

theorem xframe_refl (X : Implications) (b : Nat) : XFrame X X b := by
  refine ⟨rfl, rfl, fun k a' h => ?_⟩
  rw [entW_of h]; omega

theorem frame_of {c : AccCtx} {gas : Nat} {o : HostOut AccCtx} {b : Nat} (hX : XFrame c.1 o.ctx.1 b)
    (hg : o.gas + 2193 * b ≤ gas) : Frame c gas o := by
  obtain ⟨h1, h2, h3⟩ := hX
  refine ⟨by rw [h1, h2]; omega, fun k a' h => ?_, by rw [h1]; omega⟩
  have h4 := h3 k a' h
  have h5 : o.gas / 2193 + b ≤ gas / 2193 := by omega
  omega

/-- `putAcct` of an account with at most `b` more entries. -/
theorem putAcct_xframe (X : Implications) (D : Nat) (a a' : ServiceAccount)
    (hD : X.state.accounts.get? D = some a) (b : Nat) (hs : a'.entries.size ≤ a.entries.size + b) :
    XFrame X (putAcct X D a') b := by
  refine ⟨rfl, rfl, fun k a'' h => ?_⟩
  rw [putAcct_get] at h
  by_cases e : D = k
  · subst e; simp only [↓reduceIte, Option.some.injEq] at h; subst h; rw [entW_of hD]; exact hs
  · simp only [e, ↓reduceIte] at h; rw [entW_of h]; omega

theorem storageWrite_entries (a : ServiceAccount) (k v : List UInt8) :
    (a.storageWrite k v).entries.size ≤ a.entries.size + 1 := by
  unfold ServiceAccount.storageWrite
  dsimp only
  split
  · dsimp only
    have := Std.ExtTreeMap.size_erase_le (t := a.entries) (k := ServiceAccount.storageKey k); omega
  · exact Std.ExtTreeMap.size_insert_le

theorem requestSet_entries (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    (a.requestSet h z t).entries.size ≤ a.entries.size + 1 := by
  unfold ServiceAccount.requestSet
  exact Std.ExtTreeMap.size_insert_le

theorem requestSet_entries_present (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat)
    (hp : (a.requestGet h z).isSome) : (a.requestSet h z t).entries.size = a.entries.size := by
  unfold ServiceAccount.requestSet
  rw [Std.ExtTreeMap.size_insert]
  have : a.entries.contains (ServiceAccount.requestKey h z) = true := by
    unfold ServiceAccount.requestGet at hp
    split at hp
    · rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, ← Std.ExtTreeMap.get?_eq_getElem?]
      cases hh : a.entries.get? (ServiceAccount.requestKey h z) with
      | none => rw [hh] at hp; simp at hp
      | some _ => rfl
    · simp at hp
  simp [this]

theorem requestErase_entries (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).entries.size ≤ a.entries.size := by
  unfold ServiceAccount.requestErase
  split
  · exact Std.ExtTreeMap.size_erase_le
  · exact Nat.le_refl _

theorem writeStep_xframe (X : Implications) (D : Nat) (k v : List UInt8) :
    XFrame X (writeStep X D k v).2 1 := by
  unfold writeStep
  split
  · exact xframe_refl X 1
  · rename_i a ha
    split
    · exact xframe_refl X 1
    · split
      · exact xframe_refl X 1
      · exact putAcct_xframe X D a _ ha 1 (storageWrite_entries a k v)

theorem solicitStep_xframe (X : Implications) (D : Nat) (h : List UInt8) (z slot : Nat) :
    XFrame X (solicitStep X D h z slot).2 1 := by
  unfold solicitStep
  split
  · exact xframe_refl X 1
  · rename_i a ha
    split
    · exact xframe_refl X 1
    · dsimp only
      split
      · exact xframe_refl X 1
      · split
        · exact xframe_refl X 1
        · exact putAcct_xframe X D a _ ha 1 (requestSet_entries a h z _)

theorem forgetAccount_entries (a a' : ServiceAccount) (h : List UInt8) (z slot period : Nat)
    (ha : forgetAccount a h z slot period = some a') : a'.entries.size ≤ a.entries.size := by
  unfold forgetAccount at ha
  dsimp only at ha
  split at ha
  · simp only [Option.some.injEq] at ha; subst ha; exact requestErase_entries a h z
  · split at ha
    · simp only [Option.some.injEq] at ha; subst ha; exact requestErase_entries a h z
    · simp at ha
  · rename_i hq
    simp only [Option.some.injEq] at ha; subst ha
    exact Nat.le_of_eq (requestSet_entries_present a h z _ (by rw [hq]; rfl))
  · rename_i hq
    split at ha
    · simp only [Option.some.injEq] at ha; subst ha
      exact Nat.le_of_eq (requestSet_entries_present a h z _ (by rw [hq]; rfl))
    · simp at ha
  · simp at ha

theorem forgetStep_xframe (X : Implications) (D : Nat) (h : List UInt8) (z slot period : Nat) :
    XFrame X (forgetStep X D h z slot period).2 0 := by
  unfold forgetStep
  split
  · exact xframe_refl X 0
  · rename_i a ha
    split
    · rename_i a' ha'
      split
      · exact xframe_refl X 0
      · exact putAcct_xframe X D a a' ha 0 (by have := forgetAccount_entries a a' h z slot period ha'; omega)
    · exact xframe_refl X 0

theorem upgradeStep_xframe (X : Implications) (D : Nat) (h : List UInt8) (g m : Nat) :
    XFrame X (upgradeStep X D h g m).2 0 := by
  unfold upgradeStep
  split
  · exact xframe_refl X 0
  · rename_i a ha
    split
    · exact xframe_refl X 0
    · exact putAcct_xframe X D a _ ha 0 (Nat.le_refl _)

theorem supervisorStep_xframe (X : Implications) (D U : Nat) :
    XFrame X (supervisorStep X D U).2 0 := by
  unfold supervisorStep
  split
  · rename_i a ua ha hu
    split
    · exact xframe_refl X 0
    · exact putAcct_xframe X D a _ ha 0 (Nat.le_refl _)
  · exact xframe_refl X 0

theorem xframe_of_accounts {X X' : Implications} (b : Nat) (h1 : X'.xfers = X.xfers)
    (h2 : X'.provisions = X.provisions) (h3 : X'.state.accounts = X.state.accounts) : XFrame X X' b := by
  refine ⟨h1, h2, fun k a' h => ?_⟩
  rw [h3] at h; rw [entW_of h]; omega

theorem new_leaf (X : Implications) (i' iStar s : Nat) (a sa sa' : ServiceAccount)
    (hs : X.state.accounts.get? s = some sa) (hsa : sa'.entries = sa.entries) (ha : a.entries.size ≤ 1) :
    XFrame X (putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa') 1 := by
  refine ⟨rfl, rfl, fun k a'' h => ?_⟩
  rw [putAcct_get] at h
  by_cases e : s = k
  · subst e; simp only [↓reduceIte, Option.some.injEq] at h; subst h; rw [entW_of hs, hsa]; omega
  · simp only [e, ↓reduceIte] at h
    rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert] at h
    by_cases e2 : i' = k
    · subst e2
      have hc : compare i' i' = Ordering.eq := Nat.compare_eq_eq.mpr rfl
      simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; omega
    · have : ¬ compare i' k = .eq := by rw [Nat.compare_eq_eq]; exact e2
      simp only [this, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?] at h
      rw [entW_of h]; omega

theorem newStep_xframe (X : Implications) (slot s i mode : Nat) (e : List UInt8) :
    XFrame X (newStep X slot s i mode e).2 1 := by
  unfold newStep
  dsimp only
  split
  · exact xframe_refl X 1
  · split
    · exact xframe_refl X 1
    · rename_i sa hs
      repeat' split
      all_goals first
        | exact xframe_refl X 1
        | (dsimp only
           refine new_leaf X _ _ s _ sa _ hs ?_ ?_
           · rfl
           · apply Nat.le_trans (requestSet_entries _ _ _ _)
             simp)

theorem ejectStep_xframe (X : Implications) (D slot : Nat) : XFrame X (ejectStep X D slot).2 0 := by
  unfold ejectStep
  split
  · exact xframe_refl X 0
  · split
    · exact xframe_refl X 0
    · refine ⟨rfl, rfl, fun k a' h => ?_⟩
      dsimp only at h
      rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert] at h
      by_cases e : X.id = k
      · subst e
        have hc : compare X.id X.id = Ordering.eq := Nat.compare_eq_eq.mpr rfl
        simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
        dsimp only
        rw [self_eq]
        cases hx : X.state.accounts.get? X.id with
        | none =>
          rw [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hx]
          simp only [Option.getD_none, default_account_eq]
          have : (∅ : Std.ExtTreeMap (List UInt8) (List UInt8) compare).size = 0 := Std.ExtTreeMap.size_empty
          simp [this]
        | some a =>
          rw [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hx, entW_of hx]; simp
      · have : ¬ compare X.id k = .eq := by rw [Nat.compare_eq_eq]; exact e
        simp only [this, ↓reduceIte, Std.ExtTreeMap.getElem?_erase] at h
        split at h
        · simp at h
        · rw [← Std.ExtTreeMap.get?_eq_getElem?] at h; rw [entW_of h]; omega

theorem blessStep_xframe (x : Implications) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat)) :
    XFrame x (blessStep x C mw vw rw o n as zs).2 0 := by
  unfold blessStep
  dsimp only
  repeat' split
  all_goals first | exact xframe_refl x 0 | exact xframe_of_accounts 0 rfl rfl rfl

theorem frame_charged {g gas : Nat} {ω : Regs} {μ : Memory} {c : AccCtx}
    {body : HostOut AccCtx → HostOut AccCtx}
    (hbody : ¬ gas < g → Frame c gas (body ⟨.cont, gas - g, ω, μ, c⟩)) :
    Frame c gas (charged g gas ω μ c body) := by
  unfold charged
  split
  · exact frame_of (b := 0) (xframe_refl c.1 0) (by dsimp only; omega)
  · rename_i h; exact hbody h

/-- A host output that keeps $x$ and does not add gas. -/
theorem frame_same {c : AccCtx} {gas : Nat} {o : HostOut AccCtx} (h1 : o.ctx.1 = c.1) (hg : o.gas ≤ gas) :
    Frame c gas o :=
  frame_of (b := 0) (by rw [h1]; exact xframe_refl c.1 0) (by omega)

/-- Closes a leaf of a host function after `frame_charged`: a step with at most `b` more entries per
    account, charged at least `2193 * b`. -/
macro "frame_leaf" : tactic => `(tactic| (
  first
  | (refine frame_of (b := 0) (xframe_refl _ 0) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 1) (writeStep_xframe _ _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 1) (solicitStep_xframe _ _ _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 1) (newStep_xframe _ _ _ _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 0) (forgetStep_xframe _ _ _ _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 0) (upgradeStep_xframe _ _ _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 0) (supervisorStep_xframe _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 0) (ejectStep_xframe _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 0) (blessStep_xframe _ _ _ _ _ _ _ _ _) ?_; simp only [AccHost.panic, r7, updX]; omega)
  | (refine frame_of (b := 0) (xframe_of_accounts 0 rfl rfl rfl) ?_; simp only [AccHost.panic, r7, updX]; omega)))

theorem write_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : Frame c gas (write gas ω μ c) := by
  rw [write_eq, write_consts.1]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem checkpoint_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (checkpoint gas ω μ c) := by
  rw [checkpoint_eq]; apply frame_charged; intro hg; dsimp only
  exact frame_same rfl (Nat.sub_le _ _)

theorem yield_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : Frame c gas (yield gas ω μ c) := by
  rw [yield_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem bless_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (bless env gas ω μ c) := by
  rw [bless_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem assign_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (assign env gas ω μ c) := by
  rw [assign_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem designate_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (designate env gas ω μ c) := by
  rw [designate_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem new_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (new env gas ω μ c) := by
  rw [new_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem upgrade_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : Frame c gas (upgrade gas ω μ c) := by
  rw [upgrade_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem supervisor_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (supervisor gas ω μ c) := by
  rw [supervisor_eq]; apply frame_charged; intro hg; dsimp only
  frame_leaf

theorem eject_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (eject env gas ω μ c) := by
  rw [eject_eq]; apply frame_charged; intro hg; dsimp only
  frame_leaf

theorem query_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : Frame c gas (query gas ω μ c) := by
  rw [query_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem solicit_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (solicit env gas ω μ c) := by
  rw [solicit_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem forget_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (forget env gas ω μ c) := by
  rw [forget_eq]; apply frame_charged; intro hg; dsimp only
  repeat' split
  all_goals frame_leaf

theorem entW_insert_le (d : Accounts) (k0 : Nat) (v : ServiceAccount) (hv : v.entries.size ≤ entW d k0)
    (k : Nat) : entW (d.insert k0 v) k ≤ entW d k := by
  unfold entW
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
  by_cases e : k0 = k
  · subst e
    have hc : compare k0 k0 = Ordering.eq := Nat.compare_eq_eq.mpr rfl
    simp only [hc, ↓reduceIte]
    exact hv
  · have : ¬ compare k0 k = .eq := by rw [Nat.compare_eq_eq]; exact e
    simp only [this, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?]
    exact Nat.le_refl _

theorem debitAcct_entries (sa : ServiceAccount) (mode amount : Nat) :
    (debitAcct sa mode amount).entries = sa.entries := by
  unfold debitAcct; split <;> rfl

theorem creditAcct_entries (da : ServiceAccount) (mode amount : Nat) :
    (creditAcct da mode amount).entries = da.entries := by
  unfold creditAcct; split <;> rfl

theorem transferAccts_entW (d : Accounts) (src dst mode amount o : Nat) (sa : ServiceAccount)
    (hs : d.get? src = some sa) (k : Nat) :
    entW (transferAccts d src dst mode amount o sa) k ≤ entW d k := by
  unfold transferAccts
  have h1 := entW_insert_le d src (debitAcct sa mode amount)
    (by rw [debitAcct_entries, entW_of hs]; exact Nat.le_refl _) k
  rw [transferCredit_eq]
  split
  · exact h1
  · split
    · rename_i da hda
      exact Nat.le_trans (entW_insert_le _ dst (creditAcct da mode amount)
        (by rw [creditAcct_entries, entW_of hda]; exact Nat.le_refl _) k) h1
    · exact h1

theorem transfer_frame (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (transfer env gas ω μ c) := by
  rw [transfer_eq]
  dsimp only
  generalize (if reg ω 12 = 0 then some [] else readMem μ (reg ω 12) env.params.memoSize) = mo
  cases mo with
  | none => apply frame_charged; intro hg; frame_leaf
  | some memo =>
    dsimp only
    cases hT : transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10)
        (reg ω 11) (reg ω 12) with
    | error e => dsimp only; apply frame_charged; intro hg; frame_leaf
    | ok d' =>
      dsimp only
      obtain ⟨A, D, hA, hD, hdo, rfl⟩ := transferCode_ok _ _ _ _ _ _ _ _ hT
      apply frame_charged; intro hg
      simp only [r7, updX]
      refine ⟨?_, fun k a' h => ?_, ?_⟩
      · by_cases ho : reg ω 12 = 0
        · simp only [ho, ↓reduceIte, List.append_nil]; omega
        · simp only [ho, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]; omega
      rotate_left
      · by_cases ho : reg ω 12 = 0
        · simp only [ho, ↓reduceIte, List.append_nil]; omega
        · simp only [ho, ↓reduceIte] at hg
          simp only [ho, ↓reduceIte, xferW, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, show Constants.CgasT = 575 from rfl]; omega
      · have h1 := transferAccts_entW _ _ (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10) (reg ω 12) _ hA k
        rw [entW_of h] at h1
        have := Nat.div_le_div_right (c := 2193)
          (Nat.sub_le gas (575 + if reg ω 12 = 0 then 0 else reg ω 11))
        dsimp only; omega

theorem provideStep_parts (X : Implications) (S : Nat) (i : List UInt8) (z : Nat) :
    (provideStep X S i z).2.xfers = X.xfers ∧ (provideStep X S i z).2.state.accounts = X.state.accounts ∧
      (provideStep X S i z).2.provisions.size ≤ X.provisions.size + 1 := by
  unfold provideStep
  split
  · exact ⟨rfl, rfl, Nat.le_succ _⟩
  · split
    · exact ⟨rfl, rfl, Nat.le_succ _⟩
    · split
      · exact ⟨rfl, rfl, Nat.le_succ _⟩
      · refine ⟨rfl, rfl, ?_⟩
        dsimp only
        rw [Std.ExtTreeSet.size_insert]; split <;> omega

theorem provide_frame (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : Frame c gas (provide gas ω μ c) := by
  rw [provide_eq]; apply frame_charged; intro hg; dsimp only
  split
  · frame_leaf
  · split
    · frame_leaf
    · rename_i i _
      obtain ⟨h1, h2, h3⟩ := provideStep_parts c.1 (tgt (reg ω 7) c.1.id) i (reg ω 9)
      refine ⟨?_, fun k a' h => ?_, ?_⟩
      · dsimp only; rw [h1]; omega
      · dsimp only at h; rw [h2] at h; rw [entW_of h]
        have := Nat.div_le_div_right (c := 2193) (Nat.sub_le gas (3980 + memGas 2264 (reg ω 9)))
        dsimp only; omega
      · dsimp only; rw [h1]; omega

/-- **Per call**: $575 |x_\mathbf{t}| + 3980 |x_\mathbf{p}| + \varrho$ and each account's entries plus
    $\varrho / 2193$ never grow. -/
theorem dispatch_frame (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    Frame c gas (dispatch env n gas ω μ c) := by
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact frame_same rfl (hostGas_gas ..)
  · rw [hostGrowHeap_ctx]; exact frame_same rfl (hostGrowHeap_gas ..)
  · rw [hostFetch_ctx]; exact frame_same rfl (hostFetch_gas ..)
  · rw [hostLookup_ctx]; exact frame_same rfl (hostLookup_gas ..)
  · rw [hostRead_ctx]; exact frame_same rfl (hostRead_gas ..)
  · exact write_frame ..
  · rw [hostInfo_ctx]; exact frame_same rfl (hostInfo_gas ..)
  · exact bless_frame ..
  · exact assign_frame ..
  · exact designate_frame ..
  · exact checkpoint_frame ..
  · exact new_frame ..
  · exact upgrade_frame ..
  · exact transfer_frame ..
  · exact eject_frame ..
  · exact query_frame ..
  · exact solicit_frame ..
  · exact forget_frame ..
  · exact yield_frame ..
  · exact provide_frame ..
  · exact supervisor_frame ..
  · split
    · exact frame_same rfl (by dsimp only; omega)
    · exact frame_same rfl (by dsimp only; omega)

theorem dispatch_lists (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    575 * (dispatch env n gas ω μ c).ctx.1.xfers.length + 3980 * (dispatch env n gas ω μ c).ctx.1.provisions.size +
        (dispatch env n gas ω μ c).gas ≤
      575 * c.1.xfers.length + 3980 * c.1.provisions.size + gas :=
  (dispatch_frame env n gas ω μ c).1

theorem dispatch_entries (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (k : Nat)
    (a' : ServiceAccount) (h : (dispatch env n gas ω μ c).ctx.1.state.accounts.get? k = some a') :
    a'.entries.size + (dispatch env n gas ω μ c).gas / 2193 ≤
      (match c.1.state.accounts.get? k with | some a => a.entries.size | none => 0) + gas / 2193 :=
  (dispatch_frame env n gas ω μ c).2.1 k a' h

/-- **Per call**: $\sum_{t \in x_\mathbf{t}} (\mathsf{M}_T + t_g) + \varrho$ never grows. -/
theorem dispatch_xferW (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    xferW (dispatch env n gas ω μ c).ctx.1.xfers + (dispatch env n gas ω μ c).gas ≤ xferW c.1.xfers + gas :=
  (dispatch_frame env n gas ω μ c).2.2

end Spec.Acc
