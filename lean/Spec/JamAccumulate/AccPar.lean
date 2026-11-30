import JAM.Accumulation

/-! # Characterisation of jam-lean's Δ* (`JAM.accPar`, GP v0.8.1 eq. `accpar`)

`Refines/JamAccumulate/Delta.lean` uses `accPar` only through these restatements: the definitions
mirror `accPar`'s `let`s, so `accPar_eq` is `rfl`, and the lemmas characterise the pieces (`oOf`
through membership in the needed list). -/

namespace Spec.Acc

open JAM

variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- $\mathbf{s}$: the services with digests, free gas or incoming transfers, ascending. -/
def ssOf (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) : List Nat :=
  ((r.flatMap fun w => w.digests.map (·.service)) ++ f.keys ++ t.map (·.dest)).eraseDups.mergeSort

/-- The services whose outcome Δ* reads. -/
def neededOf (e : PartialState) (ss : List Nat) : List Nat :=
  let E := effectiveSupervisor e.accounts
  (ss ++ ss.map E ++ e.accounts.keys.map E ++ [e.manager, e.delegator, e.registrar] ++ e.assigners).eraseDups

/-- The outcome of nothing done. -/
def noOut (e : PartialState) : AccOut := ⟨e, ∅, [], none, 0, ∅⟩

/-- $\Delta_1$ of `s` if it is needed, else nothing done. -/
def oOf (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (s : Nat) : AccOut :=
  (((neededOf e (ssOf t r f)).map fun s => (s, accOne params entropy slot e t r f s)).lookup s).getD (noOut e)

/-- $N$ applied to `s`'s outcome. -/
def accOf (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (s : Nat) : AccOut :=
  let E := effectiveSupervisor e.accounts
  discardIfBoth e s (E s) (oOf params entropy slot e t r f s) (oOf params entropy slot e t r f (E s))

/-- $\mathbf{m}$: $M(s)$ for every existing account $s$ that it keeps. -/
def mOf (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) :
    Accounts :=
  let d := e.accounts
  let E := effectiveSupervisor d
  let acc := accOf params entropy slot e t r f
  let M (s : Nat) : Option ServiceAccount :=
    if (acc s).modified.contains s then (acc s).state.accounts.get? s
    else (acc (E s)).state.accounts.get? s
  d.keys.foldl (fun mm s => match M s with
    | some a => mm.insert s a
    | none => mm) ∅

/-- $\mathbf{m}$ with the new accounts $\mathbf{n}$ added. -/
def mergedOf (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (n : Accounts) : Accounts :=
  n.foldl (fun mm k a => mm.insert k a) (mOf params entropy slot e t r f)

/-- The union of the accumulated services' provisions. -/
def provsOf (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) :
    Provisions :=
  (ssOf t r f).foldl (fun p s => p.union (accOf params entropy slot e t r f s).provisions) ∅

/-- Δ*'s merged state from the new accounts `n` (the part after $\mathbf{n}$). -/
def parState (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (n : Accounts) : PartialState :=
  let acc := accOf params entropy slot e t r f
  let accounts := integrateProvisions slot (mergedOf params entropy slot e t r f n)
    (provsOf params entropy slot e t r f)
  let eStar := (acc e.manager).state
  let assigners := (List.range e.assigners.length).map fun c =>
    let o := e.assigners.getD c 0
    pick o (eStar.assigners.getD c 0) ((acc o).state.assigners.getD c 0)
  let authQueue := (List.range e.authQueue.length).map fun c =>
    (acc (e.assigners.getD c 0)).state.authQueue.getD c []
  { accounts, staging := (acc e.delegator).state.staging, authQueue,
    manager := eStar.manager, assigners,
    delegator := pick e.delegator eStar.delegator (acc e.delegator).state.delegator,
    registrar := pick e.registrar eStar.registrar (acc e.registrar).state.registrar,
    alwaysAcc := eStar.alwaysAcc }

/-- $\Delta_*$: $\mathbf{n}$, then the merged state, with $\mathbf{t}'$, $\mathbf{b}$ and $\mathbf{u}$. -/
theorem accPar_eq (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) :
    accPar params entropy slot e t r f =
      let ss := ssOf t r f
      let acc := accOf params entropy slot e t r f
      match collectNew e.accounts (ss.map fun s => (acc s).state.accounts) with
      | .error err => .error err
      | .ok n => .ok (parState params entropy slot e t r f n, ss.flatMap (fun s => (acc s).xfers),
          ss.filterMap (fun s => (acc s).yield.map (s, ·)), ss.map fun s => (s, (acc s).gasUsed)) := by
  unfold accPar
  simp only [bind, Except.bind, pure, Except.pure]
  simp only [accOf, oOf, ssOf, neededOf, noOut, parState, mergedOf, mOf, provsOf]
  generalize collectNew _ _ = c
  cases c <;> rfl

/-! ## The pieces -/

theorem lookup_map_self {β : Type} (F : Nat → β) (l : List Nat) (s : Nat) :
    (l.map fun k => (k, F k)).lookup s = if s ∈ l then some (F s) else none := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases h : s = k
    · subst h; simp
    · have : (s == k) = false := by simpa using h
      simp [this, ih, h]

/-- $\Delta_1$ of `s` if it is needed, else nothing done. -/
theorem oOf_eq (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (s : Nat) :
    oOf params entropy slot e t r f s =
      if s ∈ neededOf e (ssOf t r f) then accOne params entropy slot e t r f s else noOut e := by
  unfold oOf
  rw [lookup_map_self]
  split <;> rfl

theorem nodup_eraseDups : ∀ (l : List Nat), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    intro hm
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm
termination_by l => l.length
decreasing_by simp; have := List.length_filter_le (fun b => !b == a) as; omega

/-- Two strictly ascending lists with the same elements are equal. -/
theorem eq_of_sorted_mem : ∀ {L₁ L₂ : List Nat}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
    (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (List.mem_cons_self)) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).mp (List.mem_cons_self)) (by simp)
  | a :: as, b :: bs, h₁, h₂, hm => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with e | e
      · exact e
      · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with e' | e'
        · exact e'.symm
        · have := h₂.1 a e; have := h₁.1 b e'; omega
    subst hab
    rw [eq_of_sorted_mem h₁.2 h₂.2 (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)]
    · have := h₁.1 x hx
      rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with e | e
      · omega
      · exact e
    · have := h₂.1 x hx
      rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with e | e
      · omega
      · exact e

/-- The source of $\mathbf{s}$. -/
def ssSrc (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) : List Nat :=
  (r.flatMap fun w => w.digests.map (·.service)) ++ f.keys ++ t.map (·.dest)

/-- $\mathbf{s}$ is the strictly ascending list of its source's elements. -/
theorem ssOf_eq_of (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (L : List Nat) (hL : L.Pairwise (· < ·)) (hm : ∀ x, x ∈ L ↔ x ∈ ssSrc t r f) :
    ssOf t r f = L := by
  unfold ssOf
  apply eq_of_sorted_mem _ hL
  · intro x
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups, hm]; rfl
  · have hs := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega)
      ((ssSrc t r f).eraseDups)
    have hn : ((ssSrc t r f).eraseDups.mergeSort fun a b => decide (a ≤ b)).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _)
    show List.Pairwise (· < ·) ((ssSrc t r f).eraseDups.mergeSort fun a b => decide (a ≤ b))
    refine (hs.and (List.nodup_iff_pairwise_ne.mp hn)).imp ?_
    intro a b ⟨h1, h2⟩
    simp at h1; omega

end Spec.Acc
