import Bridge.JamAccumulate
import Bridge.JamCodec
import JAM.Accumulation

/-! # The accumulation STF's state and result read as jam-lean's

`crates/jam-accumulate/src/accumulation.rs` against jam-lean's `JAM/Accumulation.lean`. Every bridge is
field by field (CLAUDE.md, "Bridges are part of the claim"):

* `readyEntryOf`: a ready-queue entry as `(report, deps)`, through jam-codec's `workReport` and
  `hashSet` (the ofList exception, under the ascending invariant);
* `accStateOf`: `AccState`, the partial state through `Bridge.Acc.partialStateOf`;
* `accStatOf`, `outputOf`, `accResultOf`: the statistics, the outputs $\theta'$ and the result;
* `accErrorOf`: the error, constructor by constructor.

`accStatOf`, `outputOf` and `accErrorOf` are injective outright; `readyEntryOf`, `accStateOf` and
`accResultOf` under the order invariants `ReadyInv` and `AccStateInv`. No theorem uses these bridges
yet; the accumulation STF (a later PR) will establish the invariants of its result. -/

open Aeneas Aeneas.Std

namespace Bridge.Acc

open jam_accumulate Bridge.JamCollections

/-- A ready-queue entry $(r, d)$. -/
def readyEntryOf (e : accumulation.ReadyEntry) : JAM.ReadyEntry :=
  (Bridge.workReport e.report, Bridge.hashSet e.deps)

/-- The accumulation state, field by field. -/
def accStateOf (s : accumulation.AccState) : JAM.AccState where
  slot := s.slot.val
  entropy := octetsOf s.entropy
  ready := s.ready.val.map (fun q => q.val.map readyEntryOf)
  accumulated := s.accumulated.val.map Bridge.hashSet
  pstate := partialStateOf s.pstate

/-- One service's statistics $(N, T, G)$. -/
def accStatOf (a : accumulation.AccStat) : JAM.AccStat := (a.digests.val, a.transfers.val, a.gas.val)

/-- An output $(s, h)$ of $\theta'$. -/
def outputOf (o : Std.U32 × Std.Array Std.U8 32#usize) : Nat × List UInt8 := (o.1.val, octetsOf o.2)

/-- A statistics entry `(service, (N, T, G))`. -/
def statEntryOf (e : Std.U32 × accumulation.AccStat) : Nat × JAM.AccStat := (e.1.val, accStatOf e.2)

/-- The accumulation result, field by field. -/
def accResultOf (r : accumulation.AccResult) : JAM.AccResult where
  state := accStateOf r.state
  stats := r.stats.val.map statEntryOf
  outputs := r.outputs.val.map outputOf

/-- The error, constructor by constructor. -/
def accErrorOf : accumulation.AccumulationError → JAM.AccumulationError
  | .NewServiceConflict i => .newServiceConflict i.val
  | .FuelExhausted => .fuelExhausted

/-- A `HashSet` is strictly ascending (as `HashSet::from_sorted` checks). -/
def HashSetSorted (v : jam_codec.HashSet) : Prop :=
  (v.val.map Bridge.hashList).Pairwise (fun a b => compare a b = .lt)

/-- The order invariants of a ready entry: its report's (`Bridge.ReportSorted`) and its dependencies'. -/
def ReadyInv (e : accumulation.ReadyEntry) : Prop := Bridge.ReportSorted e.report ∧ HashSetSorted e.deps

/-- The order invariants of the accumulation state: every ready entry's, every accumulated set
    ascending, and the partial state's (`StateInv`). -/
def AccStateInv (s : accumulation.AccState) : Prop :=
  (∀ q ∈ s.ready.val, ∀ e ∈ q.val, ReadyInv e) ∧ (∀ a ∈ s.accumulated.val, HashSetSorted a) ∧
    StateInv s.pstate

/-- `List.map f` is injective on lists whose elements satisfy `P`, when `f` is injective on `P`. -/
theorem map_injective_on {α β : Type} {P : α → Prop} {f : α → β}
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ (xs ys : List α), (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) → xs.map f = ys.map f → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf x y (hx x (by simp)) (hy y (by simp)) h.1,
      map_injective_on hf xs ys (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) h.2]

theorem readyEntryOf_injective (e₁ e₂ : accumulation.ReadyEntry) (h₁ : ReadyInv e₁) (h₂ : ReadyInv e₂)
    (h : readyEntryOf e₁ = readyEntryOf e₂) : e₁ = e₂ := by
  obtain ⟨r₁, d₁⟩ := e₁
  obtain ⟨r₂, d₂⟩ := e₂
  simp only [readyEntryOf, Prod.mk.injEq] at h
  dsimp only [ReadyInv] at h₁ h₂
  rw [Bridge.workReport_injective_of_sorted h₁.1.1 h₂.1.1 h₁.1.2 h₂.1.2 h.1,
    Bridge.hashSet_injective_of_sorted h₁.2 h₂.2 h.2]

theorem accStateOf_injective (s₁ s₂ : accumulation.AccState) (h₁ : AccStateInv s₁) (h₂ : AccStateInv s₂)
    (h : accStateOf s₁ = accStateOf s₂) : s₁ = s₂ := by
  obtain ⟨t₁, η₁, w₁, x₁, p₁⟩ := s₁
  obtain ⟨t₂, η₂, w₂, x₂, p₂⟩ := s₂
  dsimp only [AccStateInv] at h₁ h₂
  obtain ⟨hw₁, hx₁, hp₁⟩ := h₁
  obtain ⟨hw₂, hx₂, hp₂⟩ := h₂
  simp only [accStateOf, JAM.AccState.mk.injEq] at h
  obtain ⟨ht, hη, hw, hx, hp⟩ := h
  have ew : w₁ = w₂ := alloc.vec.Vec.ext _ _
    (map_injective_on (P := fun q : alloc.vec.Vec accumulation.ReadyEntry => ∀ e ∈ q.val, ReadyInv e)
      (fun a b ha hb hab => alloc.vec.Vec.ext _ _
        (map_injective_on (fun c d hc hd hcd => readyEntryOf_injective c d hc hd hcd) _ _ ha hb hab))
      _ _ hw₁ hw₂ hw)
  have ex : x₁ = x₂ := alloc.vec.Vec.ext _ _
    (map_injective_on (fun a b ha hb hab => Bridge.hashSet_injective_of_sorted ha hb hab) _ _ hx₁ hx₂ hx)
  rw [UScalar.eq_of_val_eq ht, octetsOf_injective hη, ew, ex, partialStateOf_injective _ _ hp₁ hp₂ hp]

theorem accStatOf_injective : Function.Injective accStatOf := by
  rintro ⟨n₁, t₁, g₁⟩ ⟨n₂, t₂, g₂⟩ h
  simp only [accStatOf, Prod.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2]

theorem outputOf_injective : Function.Injective outputOf := by
  rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ h
  simp only [outputOf, Prod.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, octetsOf_injective h.2]

theorem statEntryOf_injective : Function.Injective statEntryOf := by
  rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ h
  simp only [statEntryOf, Prod.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, accStatOf_injective h.2]

theorem accResultOf_injective (r₁ r₂ : accumulation.AccResult) (h₁ : AccStateInv r₁.state)
    (h₂ : AccStateInv r₂.state) (h : accResultOf r₁ = accResultOf r₂) : r₁ = r₂ := by
  obtain ⟨s₁, st₁, o₁⟩ := r₁
  obtain ⟨s₂, st₂, o₂⟩ := r₂
  simp only [accResultOf, JAM.AccResult.mk.injEq] at h
  dsimp only at h₁ h₂
  obtain ⟨hs, hst, ho⟩ := h
  rw [accStateOf_injective _ _ h₁ h₂ hs,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr statEntryOf_injective hst),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr outputOf_injective ho)]

theorem accErrorOf_injective : Function.Injective accErrorOf := by
  rintro (i₁ | _) (i₂ | _) h <;> simp only [accErrorOf, reduceCtorEq] at h
  · simp only [JAM.AccumulationError.newServiceConflict.injEq] at h
    rw [UScalar.eq_of_val_eq h]
  · rfl

end Bridge.Acc
