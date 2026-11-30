import Bridge.JamAccumulate

/-! # Bridge: Δ₁'s result (`AccOut`)

`jam_accumulate::outer::AccOut` to jam-lean's `JAM.AccOut`, field by field, through the bridges of
`Bridge.Acc` (#119): the state by `partialStateOf`, the modified services and the provisions by
`sortedSet` (the `ofList` exception of the bridge rules, with the strictly-ascending invariant in
`AccOutInv`), the transfers by `transferOf`, the 32-octet yield by `octets32` and the gas used by
its value.

The bridge assumes nothing about jam-lean's values: that jam-lean's Ψ_A only yields 32 octets and
uses less than 2^64 gas is a conclusion of the Ψ_A theorem, not a property of this bridge. -/

open Aeneas Aeneas.Std

namespace Bridge.Acc

open jam_accumulate Bridge.JamCollections Bridge.Account Bridge.Work

/-- Δ₁'s result $(\mathbf{e}, \mathbf{m}, \mathbf{t}, y, u, \mathbf{p})$, field by field. -/
def accOutOf (o : outer.AccOut) : JAM.AccOut where
  state := partialStateOf o.state
  modified := sortedSet u32Nat o.modified
  xfers := o.xfers.val.map transferOf
  yield := o.yield_.map octets32
  gasUsed := o.gas_used.val
  provisions := sortedSet provOf o.provisions

/-- The invariants of Δ₁'s result: the state's, and the modified services and provisions strictly
    ascending (as for `ImplInv`). -/
def AccOutInv (o : outer.AccOut) : Prop :=
  StateInv o.state ∧ SetInv u32Nat o.modified ∧ SetInv provOf o.provisions

theorem accOutOf_injective (o₁ o₂ : outer.AccOut) (h₁ : AccOutInv o₁) (h₂ : AccOutInv o₂)
    (h : accOutOf o₁ = accOutOf o₂) : o₁ = o₂ := by
  obtain ⟨s₁, w₁, t₁, y₁, u₁, p₁⟩ := o₁
  obtain ⟨s₂, w₂, t₂, y₂, u₂, p₂⟩ := o₂
  dsimp only [AccOutInv] at h₁ h₂
  simp only [accOutOf, JAM.AccOut.mk.injEq] at h
  obtain ⟨hs, hw, ht, hy, hu, hp⟩ := h
  have e1 := partialStateOf_injective _ _ h₁.1 h₂.1 hs
  have e2 := sortedSet_injective u32Nat u32Nat_injective _ _ h₁.2.1 h₂.2.1 hw
  have e3 : t₁ = t₂ := alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr transferOf_injective ht)
  have e4 : y₁ = y₂ := Option.map_injective octets32_injective hy
  have e6 := sortedSet_injective provOf provOf_injective _ _ h₁.2.2 h₂.2.2 hp
  rw [e1, e2, e3, e4, e6, UScalar.eq_of_val_eq hu]

/-- A gas use $(s, u)$ of $\mathbf{u}$, field by field. -/
def gasUseOf (p : Std.U32 × Std.U64) : Nat × Nat := (p.1.val, p.2.val)

theorem gasUseOf_injective : Function.Injective gasUseOf := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [gasUseOf, Prod.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2]

end Bridge.Acc
