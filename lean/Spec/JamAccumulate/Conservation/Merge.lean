import Spec.JamAccumulate.Conservation.Defs

/-! # Conservation: accPar's merge never creates value

`accPar_supply_le_of`: if every service's Δ_1 outcome meets `RunOut`, the round's output supply is at
most its input supply. -/

namespace Spec.Acc

open JAM PVM AccHost

theorem W_of_get {d d' : Accounts} {k : Nat} (h : d.get? k = d'.get? k) : wAt d k = wAt d' k := by
  unfold wAt; rw [h]

theorem total_empty_of (d : Accounts) (h : ∀ k, d.contains k = false) : total d = 0 := by
  have : d = ∅ := Std.ExtTreeMap.eq_empty_iff_forall_contains.mpr h
  subst this; rfl

/-- The total is the sum of `W` over any duplicate-free list covering the keys. -/
theorem total_eq_sum (L : List Nat) : ∀ (d : Accounts), L.Nodup → (∀ k, d.contains k = true → k ∈ L) →
    total d = (L.map (wAt d)).sum := by
  induction L with
  | nil =>
    intro d _ hc
    rw [total_empty_of d (fun k => by cases h : d.contains k; rfl; exact absurd (hc k h) (by simp))]
    rfl
  | cons k L ih =>
    intro d hn hc
    rw [List.nodup_cons] at hn
    rw [total_split d k, List.map_cons, List.sum_cons]
    have hW : (L.map (wAt (d.erase k))) = L.map (wAt d) := by
      apply List.map_congr_left
      intro q hq
      have : q ≠ k := fun h => hn.1 (h ▸ hq)
      apply W_of_get
      rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase]
      have : ¬ compare k q = .eq := fun h => this (Nat.compare_eq_eq.mp h).symm
      simp [this]
    rw [ih (d.erase k) hn.2 (fun q hq => by
      rw [Std.ExtTreeMap.contains_erase] at hq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      have h1 := hc q hq.2
      rcases List.mem_cons.mp h1 with h | h
      · subst h; simp [Nat.compare_eq_eq] at hq
      · exact h), hW]
    rfl

/-- Pointwise `≤` sums to `≤` (integers). -/
theorem sum_le_sum_int {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_comm_int {α β : Type} (L : List α) (J : List β) (f : β → α → Int) :
    (L.map fun k => (J.map fun j => f j k).sum).sum = (J.map fun j => (L.map (f j)).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_add_int]

theorem sum_sub_int {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => ((f x : Int) - g x)).sum = ((l.map f).sum : Int) - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; omega

theorem sum_nonneg_le {α : Type} [DecidableEq α] (J : List α) (f : α → Nat) (j : α) (hj : j ∈ J) :
    f j ≤ (J.map f).sum := by
  induction J with
  | nil => simp at hj
  | cons a J ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with h | h
    · subst h; omega
    · have := ih h; omega

/-- The sum over a duplicate-free sublist (by membership) is at most the sum over the list. -/
theorem sum_subset_le {α : Type} [DecidableEq α] (S J : List α) (hS : S.Nodup) (hsub : ∀ x ∈ S, x ∈ J)
    (f : α → Nat) : (S.map f).sum ≤ (J.map f).sum := by
  induction J generalizing S with
  | nil =>
    cases S with
    | nil => simp
    | cons a S => exact absurd (hsub a (by simp)) (by simp)
  | cons a J ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a ∈ S
    · have hp : S.Perm (a :: S.erase a) := List.perm_cons_erase ha
      rw [List.Perm.sum_nat (hp.map f), List.map_cons, List.sum_cons]
      have hn : (S.erase a).Nodup := hS.erase a
      have := ih (S.erase a) hn (fun x hx => by
        have hxS := (List.mem_erase_of_ne (by
          intro h; subst h; exact (List.Nodup.not_mem_erase hS) hx)).mp hx
        rcases List.mem_cons.mp (hsub x hxS) with h | h
        · subst h; exact absurd hx (List.Nodup.not_mem_erase hS)
        · exact h)
      omega
    · have := ih S hS (fun x hx => by
        rcases List.mem_cons.mp (hsub x hx) with h | h
        · subst h; exact absurd hx ha
        · exact h)
      omega

theorem nodup_eraseDups_aux_c (n : Nat) : ∀ (l : List Nat), l.length ≤ n → l.eraseDups.Nodup := by
  induction n with
  | zero => intro l hl; cases l with | nil => simp | cons a l => simp at hl
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih _ (by simp at hl; exact Nat.le_trans (List.length_filter_le _ _) hl)⟩
      rw [List.mem_eraseDups, List.mem_filter]; simp

theorem nodup_eraseDups_c (l : List Nat) : l.eraseDups.Nodup := nodup_eraseDups_aux_c l.length l (Nat.le_refl _)

theorem lookup_map_self_c {β : Type} (g : Nat → β) (l : List Nat) (s : Nat) (h : s ∈ l) :
    (l.map fun s => (s, g s)).lookup s = some (g s) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases hs : s = a
    · subst hs; simp
    · have : (s == a) = false := by simp [hs]
      rw [this]; exact ih (by simpa [hs] using h)

theorem lookup_map_self_none_c {β : Type} (g : Nat → β) (l : List Nat) (s : Nat) (h : s ∉ l) :
    (l.map fun s => (s, g s)).lookup s = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.lookup_cons]
    have hs : s ≠ a := fun e => h (e ▸ List.mem_cons_self)
    have : (s == a) = false := by simp [hs]
    rw [this]; exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

theorem mem_keys_iff (d : Accounts) (k : Nat) : k ∈ d.keys ↔ (d.get? k).isSome := by
  rw [Std.ExtTreeMap.mem_keys, ← Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.get?_eq_getElem?,
    Std.ExtTreeMap.isSome_getElem?_eq_contains]

theorem getk_insert (d : Accounts) (s k : Nat) (a : ServiceAccount) :
    (d.insert s a).get? k = if s = k then some a else d.get? k := by
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.get?_eq_getElem?]
  by_cases h : s = k
  · subst h; simp
  · have : ¬ compare s k = .eq := fun hc => h (Nat.compare_eq_eq.mp hc)
    simp [this, h]

theorem weight_requestSet (a : ServiceAccount) (h : List UInt8) (z : Nat) (tt : List Nat) :
    weight (a.requestSet h z tt) = weight a := by
  unfold ServiceAccount.requestSet weight
  split <;> rfl

/-- Integrating provisions changes no weight. -/
theorem wAt_integrate (slot : Nat) (p : Provisions) (d : Accounts) (k : Nat) :
    wAt (integrateProvisions slot d p) k = wAt d k := by
  unfold integrateProvisions
  rw [Std.ExtTreeSet.foldl_eq_foldl_toList]
  generalize p.toList = l
  induction l generalizing d with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨s, i⟩ := q
    dsimp only
    cases hs : d.get? s with
    | none => rfl
    | some a =>
      dsimp only
      split
      · unfold wAt
        rw [getk_insert]
        by_cases hk : s = k
        · subst hk; rw [hs]; simp only [↓reduceIte]
          show weight { a.requestSet _ _ _ with preimages := _ } = weight a
          rw [← weight_requestSet a (Blake2b.hash256 ⟨i.toArray⟩).toList i.length [slot]]; rfl
        · simp [hk]
      · rfl

theorem foldl_insert_none (l : List (Nat × ServiceAccount)) (m : Accounts) (k : Nat)
    (h : ∀ q ∈ l, q.1 ≠ k) : (l.foldl (fun mm q => mm.insert q.1 q.2) m).get? k = m.get? k := by
  induction l generalizing m with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldl_cons, ih _ (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), getk_insert,
      if_neg (h q List.mem_cons_self)]

theorem foldl_insert_some (l : List (Nat × ServiceAccount)) (m : Accounts) (k : Nat) (a : ServiceAccount)
    (hd : l.Pairwise (fun p q => p.1 ≠ q.1)) (hm : (k, a) ∈ l) :
    (l.foldl (fun mm q => mm.insert q.1 q.2) m).get? k = some a := by
  induction l generalizing m with
  | nil => simp at hm
  | cons q l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with h | h
    · subst h
      rw [foldl_insert_none _ _ _ (fun q' hq' => (hd.1 q' hq').symm), getk_insert]; simp
    · exact ih _ hd.2 h

/-- `n.foldl insert m`: `n` overrides `m`. -/
theorem merged_get (n m : Accounts) (k : Nat) :
    (n.foldl (fun mm k a => mm.insert k a) m).get? k = match n.get? k with
      | some a => some a
      | none => m.get? k := by
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have hd : n.toList.Pairwise (fun p q => p.1 ≠ q.1) := by
    have := Std.ExtTreeMap.distinct_keys_toList (t := n)
    exact this.imp (fun h hq => h (by rw [hq]; exact Nat.compare_eq_eq.mpr rfl))
  cases hk : n.get? k with
  | none =>
    apply foldl_insert_none
    rintro ⟨k', a⟩ hq heq
    simp only at heq
    subst heq
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, ← Std.ExtTreeMap.get?_eq_getElem?, hk] at hq
    cases hq
  | some a =>
    apply foldl_insert_some _ _ _ _ hd
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, ← Std.ExtTreeMap.get?_eq_getElem?, hk]

/-- accPar's `m`: the fold over the keys. -/
theorem foldl_m_get (M : Nat → Option ServiceAccount) (L : List Nat) (mm : Accounts) (k : Nat) :
    (L.foldl (fun mm s => match M s with | some a => mm.insert s a | none => mm) mm).get? k =
      if k ∈ L then (M k).or (mm.get? k) else mm.get? k := by
  induction L generalizing mm with
  | nil => simp
  | cons s L ih =>
    rw [List.foldl_cons, ih]
    have hstep : (match M s with | some a => mm.insert s a | none => mm).get? k =
        if s = k then (M k).or (mm.get? k) else mm.get? k := by
      by_cases hs : s = k
      · subst hs; cases M s <;> simp [getk_insert]
      · cases M s with
        | none => simp [hs]
        | some a => rw [getk_insert, if_neg hs]; simp [hs]
    rw [hstep]
    by_cases hk : k ∈ L
    · simp only [hk, ↓reduceIte, List.mem_cons, or_true]
      by_cases hs : s = k
      · subst hs; cases M s <;> simp
      · simp [hs]
    · by_cases hs : s = k
      · subst hs; simp [hk]
      · have : k ∉ s :: L := by simp [hk, Ne.symm hs]
        simp [hk, hs, this]

/-- What `collectNew` returns: new keys only, each from one of the outputs. -/
theorem collectNew_get (d : Accounts) (outs : List Accounts) (n : Accounts)
    (h : collectNew d outs = .ok n) (k : Nat) (a : ServiceAccount) (hk : n.get? k = some a) :
    d.contains k = false ∧ ∃ acc ∈ outs, acc.get? k = some a := by
  let Inv (n : Accounts) : Prop := ∀ k a, n.get? k = some a → d.contains k = false ∧ ∃ acc ∈ outs, acc.get? k = some a
  have inner : ∀ (acc : Accounts), acc ∈ outs → ∀ (l : List (Nat × ServiceAccount)),
      (∀ q ∈ l, acc.get? q.1 = some q.2) → ∀ (n0 n' n'' : Accounts), Inv n' →
      l.foldlM (fun (n'' : Accounts) (q : Nat × ServiceAccount) =>
        (if d.contains q.1 then .ok n'' else if n0.contains q.1 then .error (.newServiceConflict q.1)
         else .ok (n''.insert q.1 q.2) : Except AccumulationError Accounts)) n' = .ok n'' → Inv n'' := by
    intro acc hacc l
    induction l with
    | nil => intro _ n0 n' n'' hi h; simp [List.foldlM, pure, Except.pure] at h; subst h; exact hi
    | cons q l ih =>
      intro hl n0 n' n'' hi h
      simp only [List.foldlM, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i v hv
        refine ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) n0 v n'' ?_ h
        intro k' a' hk'
        split at hv
        · cases hv; exact hi k' a' hk'
        · split at hv
          · cases hv
          · rename_i hdc _
            cases hv
            rw [getk_insert] at hk'
            by_cases hq : q.1 = k'
            · rw [if_pos hq] at hk'
              cases hk'
              subst hq
              exact ⟨Bool.eq_false_iff.mpr (fun hh => hdc (Std.ExtTreeMap.contains_iff_mem.mp hh)), acc, hacc, hl q List.mem_cons_self⟩
            · rw [if_neg hq] at hk'; exact hi k' a' hk'
  have outer : ∀ (l : List Accounts), (∀ acc ∈ l, acc ∈ outs) → ∀ (n' n'' : Accounts), Inv n' →
      l.foldlM (fun (n : Accounts) (acc : Accounts) =>
        acc.foldlM (fun (n' : Accounts) k a =>
          (if d.contains k then .ok n'
          else if n.contains k then .error (.newServiceConflict k)
          else .ok (n'.insert k a) : Except AccumulationError Accounts)) n) n' = .ok n'' → Inv n'' := by
    intro l
    induction l with
    | nil => intro _ n' n'' hi h; simp [List.foldlM, pure, Except.pure] at h; subst h; exact hi
    | cons acc l ih =>
      intro hl n' n'' hi h
      simp only [List.foldlM, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i v hv
        refine ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) v n'' ?_ h
        rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at hv
        exact inner acc (hl acc List.mem_cons_self) acc.toList
          (fun q hq => by
            rw [Std.ExtTreeMap.get?_eq_getElem?]
            exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hq) n' n' v hi hv
  exact outer outs (fun a ha => ha) ∅ n (fun k a hk => by simp [Std.ExtTreeMap.get?_eq_getElem?] at hk) h k a hk

theorem newPart_split (d : Accounts) (e : PartialState) (k : Nat) :
    newPart d e = (if e.accounts.contains k then 0 else wAt d k) + newPart (d.erase k) e := by
  unfold newPart
  have hp := ((toList_perm_erase d k).filter (fun p => !e.accounts.contains p.1)).map (fun p => weight p.2)
  rw [List.Perm.sum_nat hp]
  unfold wAt
  cases d.get? k <;> by_cases hc : e.accounts.contains k <;> simp [hc, List.filter_cons]

theorem newPart_eq_sum (e : PartialState) (L : List Nat) : ∀ (d : Accounts), L.Nodup →
    (∀ k, d.contains k = true → e.accounts.contains k = false → k ∈ L) →
    (∀ k ∈ L, e.accounts.contains k = false) → newPart d e = (L.map (wAt d)).sum := by
  induction L with
  | nil =>
    intro d _ hc _
    unfold newPart
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · rintro ⟨k, v⟩ hk
      have hdk : d.contains k = true := by
        rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hk
        rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, hk]; rfl
      cases he : e.accounts.contains k
      · exact absurd (hc k hdk he) (by simp)
      · simp [he]
  | cons k L ih =>
    intro d hn hc hL
    rw [List.nodup_cons] at hn
    rw [newPart_split d e k, if_neg (by simp [hL k List.mem_cons_self]), List.map_cons, List.sum_cons]
    have hW : (L.map (wAt (d.erase k))) = L.map (wAt d) := by
      apply List.map_congr_left
      intro q hq
      have hqk : q ≠ k := fun h => hn.1 (h ▸ hq)
      unfold wAt
      rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase]
      have : ¬ compare k q = .eq := fun h => hqk (Nat.compare_eq_eq.mp h).symm
      simp [this]
    rw [ih (d.erase k) hn.2 (fun q hq he => by
      rw [Std.ExtTreeMap.contains_erase] at hq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      rcases List.mem_cons.mp (hc q hq.2 he) with h | h
      · subst h; simp [Nat.compare_eq_eq] at hq
      · exact h) (fun q hq => hL q (List.mem_cons_of_mem _ hq)), hW]

theorem sum_le_sum_nat {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_comm_nat {α β : Type} (L : List α) (J : List β) (f : β → α → Nat) :
    (L.map fun k => (J.map fun j => f j k).sum).sum = (J.map fun j => (L.map (f j)).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; rw [sum_add_nat]

theorem sum_ite_single (J : List Nat) (hJ : J.Nodup) (x : Nat) (hx : x ∈ J) (c : Nat → Nat) :
    (J.map fun j => if x = j then c j else 0).sum = c x := by
  induction J with
  | nil => simp at hx
  | cons a J ih =>
    rw [List.nodup_cons] at hJ
    simp only [List.map_cons, List.sum_cons]
    by_cases h : x = a
    · subst h
      have : (J.map fun j => if x = j then c j else 0).sum = 0 := by
        rw [List.sum_eq_zero]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        have : x ≠ j := fun e => hJ.1 (e ▸ hj)
        simp [this]
      simp [this]
    · simp only [h, ↓reduceIte, Nat.zero_add]
      exact ih hJ.2 (by simpa [h] using hx)

theorem sum_ite_le (J : List Nat) (hJ : J.Nodup) (x c : Nat) :
    (J.map fun j => if x = j then c else 0).sum ≤ c := by
  by_cases hx : x ∈ J
  · rw [sum_ite_single J hJ x hx (fun _ => c)]
  · rw [List.sum_eq_zero]; · exact Nat.zero_le _
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have : x ≠ j := fun e => hx (e ▸ hj)
    simp [this]

/-- Splitting the keys by the run they come from. -/
theorem partition_sum (J K : List Nat) (hJ : J.Nodup) (R : Nat → Nat) (hR : ∀ s ∈ K, R s ∈ J)
    (g : Nat → Nat → Nat) :
    (J.map fun j => ((K.filter fun s => decide (R s = j)).map (g j)).sum).sum = (K.map fun s => g (R s) s).sum := by
  induction K with
  | nil => simp
  | cons a K ih =>
    have hstep : ∀ j, (((a :: K).filter fun s => decide (R s = j)).map (g j)).sum =
        (if R a = j then g j a else 0) + ((K.filter fun s => decide (R s = j)).map (g j)).sum := by
      intro j; by_cases h : R a = j <;> simp [List.filter_cons, h]
    simp only [hstep]
    rw [sum_add_nat, ih (fun s hs => hR s (List.mem_cons_of_mem _ hs)),
      sum_ite_single J hJ (R a) (hR a List.mem_cons_self) (fun j => g j a)]
    simp

theorem sum_credit_le (e : PartialState) (t : List DeferredTransfer) (J : List Nat) (hJ : J.Nodup) :
    (J.map (credit e t)).sum ≤ (t.map (·.amount)).sum := by
  have h1 : (J.map (credit e t)).sum ≤ (J.map fun j => ((t.filter (·.dest == j)).map (·.amount)).sum).sum :=
    sum_le_sum_nat _ _ _ (fun j _ => by unfold credit; split <;> omega)
  refine Nat.le_trans h1 ?_
  clear h1
  induction t with
  | nil => simp
  | cons x t ih =>
    have hstep : ∀ j, (((x :: t).filter (·.dest == j)).map (·.amount)).sum =
        (if x.dest = j then x.amount else 0) + ((t.filter (·.dest == j)).map (·.amount)).sum := by
      intro j; by_cases h : x.dest = j <;> simp [List.filter_cons, h]
    simp only [hstep, sum_add_nat, List.map_cons, List.sum_cons]
    have := sum_ite_le J hJ x.dest x.amount
    omega

theorem sum_flatMap_amount {α : Type} (l : List α) (g : α → List DeferredTransfer) :
    ((l.flatMap g).map (·.amount)).sum = (l.map fun s => ((g s).map (·.amount)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

section
variable (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
  (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)

/-- accPar's `ss`. -/
def mSS : List Nat :=
  ((r.flatMap fun w => w.digests.map (·.service)) ++ f.keys ++ t.map (·.dest)).eraseDups.mergeSort

/-- accPar's `needed`. -/
def mNeeded : List Nat :=
  (mSS t r f ++ (mSS t r f).map (effectiveSupervisor e.accounts) ++
    e.accounts.keys.map (effectiveSupervisor e.accounts) ++ [e.manager, e.delegator, e.registrar] ++
    e.assigners).eraseDups

/-- accPar's `o`. -/
def mO (s : Nat) : AccOut :=
  (((mNeeded e t r f).map fun s => (s, accOne params entropy slot e t r f s)).lookup s).getD
    ⟨e, ∅, [], none, 0, ∅⟩

/-- accPar's `acc`. -/
def mAcc (s : Nat) : AccOut :=
  discardIfBoth e s (effectiveSupervisor e.accounts s) (mO params entropy slot e t r f s)
    (mO params entropy slot e t r f (effectiveSupervisor e.accounts s))

/-- accPar's `M`. -/
def mM (s : Nat) : Option ServiceAccount :=
  if (mAcc params entropy slot e t r f s).modified.contains s then
    (mAcc params entropy slot e t r f s).state.accounts.get? s
  else (mAcc params entropy slot e t r f (effectiveSupervisor e.accounts s)).state.accounts.get? s

/-- accPar's `m`. -/
def mMap : Accounts :=
  e.accounts.keys.foldl (fun mm s => match mM params entropy slot e t r f s with
    | some a => mm.insert s a
    | none => mm) ∅

theorem mSS_nodup : (mSS t r f).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups_c _)

theorem mem_mNeeded (s : Nat) : s ∈ mNeeded e t r f ↔
    s ∈ mSS t r f ∨ s ∈ (mSS t r f).map (effectiveSupervisor e.accounts) ∨
      s ∈ e.accounts.keys.map (effectiveSupervisor e.accounts) ∨ s ∈ [e.manager, e.delegator, e.registrar] ∨
      s ∈ e.assigners := by
  simp only [mNeeded, List.mem_eraseDups, List.mem_append, or_assoc]

theorem mO_needed (s : Nat) (hs : s ∈ mNeeded e t r f) :
    mO params entropy slot e t r f s = accOne params entropy slot e t r f s := by
  simp only [mO, lookup_map_self_c _ _ s hs, Option.getD_some]

theorem mO_not_needed (s : Nat) (hs : s ∉ mNeeded e t r f) :
    mO params entropy slot e t r f s = ⟨e, ∅, [], none, 0, ∅⟩ := by
  unfold mO
  rw [lookup_map_self_none_c _ _ s hs]; rfl

/-- The run each account of `e` is taken from. -/
def mR (s : Nat) : Nat :=
  if (mAcc params entropy slot e t r f s).modified.contains s then s else effectiveSupervisor e.accounts s

theorem mAcc_cases (j : Nat) : mAcc params entropy slot e t r f j = mO params entropy slot e t r f j ∨
    ((mAcc params entropy slot e t r f j).state = e ∧ (mAcc params entropy slot e t r f j).modified = ∅ ∧
      (mAcc params entropy slot e t r f j).xfers = []) := by
  unfold mAcc discardIfBoth; split
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl rfl

theorem mAcc_of_mod (j s : Nat) (h : (mAcc params entropy slot e t r f j).modified.contains s = true) :
    mAcc params entropy slot e t r f j = mO params entropy slot e t r f j := by
  rcases mAcc_cases params entropy slot e t r f j with h' | ⟨-, hm, -⟩
  · exact h'
  · rw [hm] at h; simp at h

theorem mR_needed (s : Nat) (hs : (e.accounts.get? s).isSome) :
    mR params entropy slot e t r f s ∈ mNeeded e t r f := by
  unfold mR
  split
  · rename_i h
    by_contra hn
    rw [mAcc_of_mod params entropy slot e t r f s s h, mO_not_needed params entropy slot e t r f s hn] at h
    simp at h
  · rw [mem_mNeeded]
    refine Or.inr (Or.inr (Or.inl ?_))
    exact List.mem_map.mpr ⟨s, (mem_keys_iff _ _).mpr hs, rfl⟩

theorem mR_covers (hrun : ∀ s, RunOut e t s (accOne params entropy slot e t r f s)) (j : Nat)
    (hj : j ∈ mNeeded e t r f) :
    Covers e (mAcc params entropy slot e t r f j).modified (fun s => decide (mR params entropy slot e t r f s = j)) := by
  intro s hs hm
  have hj' := mAcc_of_mod params entropy slot e t r f j s hm
  have hmo : (mO params entropy slot e t r f j).modified.contains s = true := hj' ▸ hm
  have hown := (hrun j).owned s hs (by rw [← mO_needed params entropy slot e t r f j hj]; exact hmo)
  simp only [decide_eq_true_eq]
  unfold mR
  rcases hown with h | h
  · subst h; simp [hm]
  · by_cases hjs : j = s
    · subst hjs; simp [hm]
    · split
      · rename_i hs'
        exfalso
        have hacc := mAcc_of_mod params entropy slot e t r f s s hs'
        have hms : (mO params entropy slot e t r f s).modified.contains s = true := hacc ▸ hs'
        revert hacc
        unfold mAcc discardIfBoth
        rw [if_pos ⟨hms, by rw [← h]; exact hjs, by rw [← h]; exact hmo⟩]
        intro hc
        rw [← hc] at hms
        simp at hms
      · exact h.symm

theorem newPart_self : newPart e.accounts e = 0 := by
  unfold newPart
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · rintro ⟨k, v⟩ hk
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hk
    have : e.accounts.contains k = true := by
      rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, hk]; rfl
    simp [this]

/-- Each needed run's value bound, at `P_j := (R · = j)`. -/
theorem mAcc_value (hrun : ∀ s, RunOut e t s (accOne params entropy slot e t r f s)) (j : Nat)
    (hj : j ∈ mNeeded e t r f) :
    oldPart (mAcc params entropy slot e t r f j).state.accounts e (fun s => decide (mR params entropy slot e t r f s = j)) +
      newPart (mAcc params entropy slot e t r f j).state.accounts e +
      ((mAcc params entropy slot e t r f j).xfers.map (·.amount)).sum ≤
    oldPart e.accounts e (fun s => decide (mR params entropy slot e t r f s = j)) + credit e t j := by
  have hc := mR_covers params entropy slot e t r f hrun j hj
  rcases mAcc_cases params entropy slot e t r f j with h | ⟨h1, -, h3⟩
  · rw [h, mO_needed params entropy slot e t r f j hj] at hc ⊢
    exact (hrun j).value _ hc
  · rw [h1, h3, newPart_self]; simp

theorem accPar_ok (eStar tStar bStar uStar)
    (h : accPar params entropy slot e t r f = .ok (eStar, tStar, bStar, uStar)) :
    ∃ n, collectNew e.accounts ((mSS t r f).map fun s => (mAcc params entropy slot e t r f s).state.accounts) = .ok n ∧
      eStar.accounts = integrateProvisions slot (n.foldl (fun mm k a => mm.insert k a)
        (mMap params entropy slot e t r f))
        ((mSS t r f).foldl (fun p s => p.union (mAcc params entropy slot e t r f s).provisions) ∅) ∧
      tStar = (mSS t r f).flatMap fun s => (mAcc params entropy slot e t r f s).xfers := by
  unfold accPar at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i n hn
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -, -⟩ := h
    subst h1 h2
    exact ⟨n, hn, rfl, rfl⟩

/-- **accPar's merge never creates value**: given each service's `RunOut`, the round's output supply
    (total balance plus the new deferred transfers) is at most its input supply. -/
theorem accPar_supply_le_of (hrun : ∀ s, RunOut e t s (accOne params entropy slot e t r f s))
    (eStar : PartialState) (tStar : List DeferredTransfer) (bStar : List (Nat × List UInt8))
    (uStar : List (Nat × Nat))
    (h : accPar params entropy slot e t r f = .ok (eStar, tStar, bStar, uStar)) :
    supply eStar.accounts tStar ≤ supply e.accounts t := by
  obtain ⟨n, hn, hacc, hx⟩ := accPar_ok params entropy slot e t r f eStar tStar bStar uStar h
  let A := mAcc params entropy slot e t r f
  let R := mR params entropy slot e t r f
  let J := mNeeded e t r f
  let ss := mSS t r f
  let K := e.accounts.keys
  have hJ : J.Nodup := nodup_eraseDups_c _
  have hK : K.Nodup := Std.ExtTreeMap.nodup_keys
  have hss : ss.Nodup := mSS_nodup t r f
  have hssJ : ∀ j ∈ ss, j ∈ J := fun j hj => (mem_mNeeded e t r f j).mpr (Or.inl hj)
  have hKe : ∀ s ∈ K, (e.accounts.get? s).isSome := fun s hs => (mem_keys_iff _ _).mp hs
  have hRJ : ∀ s ∈ K, R s ∈ J := fun s hs => mR_needed params entropy slot e t r f s (hKe s hs)
  let Lnew : List Nat := ((eStar.accounts.keys ++ J.flatMap fun j => (A j).state.accounts.keys).eraseDups).filter
    (fun k => !e.accounts.contains k)
  have hLn : Lnew.Nodup := (nodup_eraseDups_c _).filter _
  have hLne : ∀ k ∈ Lnew, e.accounts.contains k = false := fun k hk => by
    simpa using (List.mem_filter.mp hk).2
  have hcontK : ∀ k, e.accounts.contains k = true → k ∈ K := fun k hk =>
    Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.contains_iff_mem.mp hk)
  have hKcont : ∀ k ∈ K, e.accounts.contains k = true := fun k hk =>
    Std.ExtTreeMap.contains_iff_mem.mpr (Std.ExtTreeMap.mem_keys.mp hk)
  -- the final total split into old and new keys
  have htf : total eStar.accounts = (K.map (wAt eStar.accounts)).sum + (Lnew.map (wAt eStar.accounts)).sum := by
    rw [total_eq_sum (K ++ Lnew) eStar.accounts ?_ ?_, List.map_append, List.sum_append]
    · rw [List.nodup_append]
      refine ⟨hK, hLn, fun a ha b hb hab => ?_⟩
      subst hab
      have := hKcont a ha; rw [hLne a hb] at this; cases this
    · intro k hk
      rw [List.mem_append]
      cases hc : e.accounts.contains k
      · right
        refine List.mem_filter.mpr ⟨?_, by simp [hc]⟩
        rw [List.mem_eraseDups, List.mem_append]
        exact Or.inl (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.contains_iff_mem.mp hk))
      · exact Or.inl (hcontK k hc)
  have hte : total e.accounts = (K.map (wAt e.accounts)).sum :=
    total_eq_sum K e.accounts hK (fun k hk => hcontK k hk)
  -- the final account at an old key comes from its run
  have hn_old : ∀ s, e.accounts.contains s = true → n.get? s = none := by
    intro s hs
    cases hg : n.get? s with
    | none => rfl
    | some a =>
      have := (collectNew_get _ _ n hn s a hg).1
      rw [hs] at this; cases this
  have hfinal_old : ∀ s ∈ K, wAt eStar.accounts s = wAt (A (R s)).state.accounts s := by
    intro s hs
    rw [hacc, wAt_integrate]
    apply W_of_get
    rw [merged_get, hn_old s (hKcont s hs)]
    dsimp only
    unfold mMap
    rw [foldl_m_get, if_pos hs]
    have : ((∅ : Accounts).get? s) = none := by simp [Std.ExtTreeMap.get?_eq_getElem?]
    rw [this, Option.or_none]
    show mM params entropy slot e t r f s = _
    unfold mM
    show _ = (mAcc params entropy slot e t r f (mR params entropy slot e t r f s)).state.accounts.get? s
    unfold mR
    split <;> rfl
  have hfinal_new : ∀ k ∈ Lnew, wAt eStar.accounts k ≤ (ss.map fun j => wAt (A j).state.accounts k).sum := by
    intro k hk
    have hke := hLne k hk
    rw [hacc, wAt_integrate]
    have hm : (mMap params entropy slot e t r f).get? k = none := by
      unfold mMap
      rw [foldl_m_get, if_neg (fun hh => by rw [hKcont k hh] at hke; cases hke)]
      simp [Std.ExtTreeMap.get?_eq_getElem?]
    unfold wAt
    rw [merged_get]
    cases hg : n.get? k with
    | none => dsimp only; rw [hm]; exact Nat.zero_le _
    | some a =>
      obtain ⟨-, acc, hmem, hga⟩ := collectNew_get _ _ n hn k a hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
      have := sum_nonneg_le ss (fun j => wAt (A j).state.accounts k) j hj
      have hw : wAt (A j).state.accounts k = weight a := by unfold wAt; rw [hga]
      dsimp only
      rw [← hw]; exact this
  -- newPart as a sum over Lnew
  have hnew : ∀ j ∈ J, newPart (A j).state.accounts e = (Lnew.map (wAt (A j).state.accounts)).sum := by
    intro j hj
    apply newPart_eq_sum e Lnew _ hLn _ hLne
    intro k hk hke
    refine List.mem_filter.mpr ⟨?_, by simp [hke]⟩
    rw [List.mem_eraseDups, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨j, hj, Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.contains_iff_mem.mp hk)⟩)
  -- the runs' bounds, summed
  have hsum := sum_le_sum_nat J _ _ (fun j hj => mAcc_value params entropy slot e t r f hrun j hj)
  rw [sum_add_nat, sum_add_nat, sum_add_nat] at hsum
  have hold1 : (J.map fun j => oldPart (A j).state.accounts e (fun s => decide (R s = j))).sum =
      (K.map (wAt eStar.accounts)).sum := by
    unfold oldPart
    rw [partition_sum J K hJ R hRJ (fun j s => wAt (A j).state.accounts s)]
    exact (List.map_congr_left (fun s hs => (hfinal_old s hs).symm)).symm ▸ rfl
  have hold2 : (J.map fun j => oldPart e.accounts e (fun s => decide (R s = j))).sum = total e.accounts := by
    unfold oldPart
    rw [partition_sum J K hJ R hRJ (fun _ s => wAt e.accounts s), hte]
  have hcred := sum_credit_le e t J hJ
  have hnewsum : (Lnew.map (wAt eStar.accounts)).sum ≤ (J.map fun j => newPart (A j).state.accounts e).sum := by
    calc (Lnew.map (wAt eStar.accounts)).sum
        ≤ (Lnew.map fun k => (ss.map fun j => wAt (A j).state.accounts k).sum).sum :=
          sum_le_sum_nat _ _ _ hfinal_new
      _ = (ss.map fun j => (Lnew.map (wAt (A j).state.accounts)).sum).sum := sum_comm_nat _ _ _
      _ = (ss.map fun j => newPart (A j).state.accounts e).sum := by
          rw [List.map_congr_left (fun j hj => (hnew j (hssJ j hj)).symm)]
      _ ≤ (J.map fun j => newPart (A j).state.accounts e).sum := sum_subset_le ss J hss hssJ _
  have hxs : (tStar.map (·.amount)).sum ≤ (J.map fun j => ((A j).xfers.map (·.amount)).sum).sum := by
    rw [hx, sum_flatMap_amount]
    exact sum_subset_le ss J hss hssJ _
  unfold supply
  have hold1' := hold1
  simp only [A, R] at hold1' hold2 hsum hnewsum hxs
  omega

end

end Spec.Acc
