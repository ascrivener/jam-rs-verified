import Generated.JamAccumulate.Funs
import Bridge.JamAccount
import Bridge.JamWork
import JAM.Accumulate

/-! # The Rust accumulation context read as jam-lean's `JAM.AccCtx`

Every bridge here is logic-free (field by field), lossless and proved injective (CLAUDE.md,
"Bridges are part of the claim"):

* `octetsOf`: a fixed-size octet array (a staging key, a queue hash) as `List UInt8`;
* `partialStateOf`: `PartialState` as `JAM.PartialState`. The accounts and the always-accumulate
  map are read through `Bridge.JamCollections.sortedMap` (the ofList exception);
* `provOf`: a provision as the pair `(service, blob)`;
* `implicationsOf`: `Implications` as `JAM.Implications`. The provisions (a vector kept strictly
  ascending in jam-lean's lexicographic order) and the modified services (a `SortedSet`) are read
  through `Bridge.JamCollections.sortedSet` (the ofList exception);
* `ctxOf`: the context `(x, y)`.

The ofList reads are injective only under the strictly-ascending invariants, collected in `CtxInv`
(`ctxOf_injective`). Every host function on the context returns `CtxInv` of its result. -/

open Aeneas Aeneas.Std

namespace Bridge.Acc

open jam_accumulate Bridge.JamCollections Bridge.Account Bridge.Work

/-- A fixed-size octet array as jam-lean's octet sequence. -/
def octetsOf {n : Usize} (a : Std.Array Std.U8 n) : List UInt8 := a.val.map (fun b => UInt8.ofNat b.val)

theorem octetsOf_injective {n : Usize} : Function.Injective (octetsOf (n := n)) := by
  intro a b h
  simp only [octetsOf] at h
  exact Std.Array.ext a b ((Bridge.map_ofNat_inj a.val b.val).mp h)

/-- The partial state $\mathbb{S}$, field by field. -/
def partialStateOf (s : ctx.PartialState) : JAM.PartialState where
  accounts := accountsOf s.accounts
  staging := s.staging.val.map octetsOf
  authQueue := s.auth_queue.val.map (fun q => q.val.map octetsOf)
  manager := s.manager.val
  assigners := s.assigners.val.map (·.val)
  delegator := s.delegator.val
  registrar := s.registrar.val
  alwaysAcc := sortedMap u32Nat (·.val) s.always_acc

/-- A provision $(s, \mathbf{b})$. -/
def provOf (p : ctx.Provision) : Nat × List UInt8 := (p.service.val, bytes p.blob)

theorem provOf_injective : Function.Injective provOf := by
  rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
  simp only [provOf, Prod.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, bytes_injective h.2]

/-- The implications $\mathbb{L}$, field by field. -/
def implicationsOf (x : ctx.Implications) : JAM.Implications where
  id := x.id.val
  state := partialStateOf x.state
  nextFree := x.next_free.val
  xfers := x.xfers.val.map transferOf
  yield := x.yield_.map octets32
  provisions := sortedSet provOf x.provisions
  modified := sortedSet u32Nat x.modified

/-- The context $(x, y)$. -/
def ctxOf (c : ctx.AccCtx) : JAM.AccCtx := (implicationsOf c.x, implicationsOf c.y)

/-- The invariants of a partial state: the accounts dictionary's (ascending ids, each account's
    dictionaries ascending) and the always-accumulate map's. -/
def StateInv (s : ctx.PartialState) : Prop :=
  AccountsInv s.accounts ∧ MapInv u32Nat s.always_acc

/-- The invariants of implications: the state's, provisions and modified services ascending. -/
def ImplInv (x : ctx.Implications) : Prop :=
  StateInv x.state ∧ SetInv provOf x.provisions ∧ SetInv u32Nat x.modified

/-- The invariants of a context: both dimensions'. -/
def CtxInv (c : ctx.AccCtx) : Prop := ImplInv c.x ∧ ImplInv c.y

theorem u32_val_injective : Function.Injective (fun x : Std.U32 => x.val) :=
  fun _ _ h => UScalar.eq_of_val_eq h

theorem u64_val_injective : Function.Injective (fun x : Std.U64 => x.val) :=
  fun _ _ h => UScalar.eq_of_val_eq h

theorem u32Nat_injective : Function.Injective u32Nat := fun _ _ h => UScalar.eq_of_val_eq h

theorem partialStateOf_injective (s₁ s₂ : ctx.PartialState) (h₁ : StateInv s₁) (h₂ : StateInv s₂)
    (h : partialStateOf s₁ = partialStateOf s₂) : s₁ = s₂ := by
  obtain ⟨a₁, st₁, q₁, m₁, as₁, v₁, r₁, z₁⟩ := s₁
  obtain ⟨a₂, st₂, q₂, m₂, as₂, v₂, r₂, z₂⟩ := s₂
  dsimp only [StateInv] at h₁ h₂
  simp only [partialStateOf, JAM.PartialState.mk.injEq] at h
  obtain ⟨ha, hst, hq, hm, has, hv, hr, hz⟩ := h
  have e1 := accountsOf_injective _ _ h₁.1 h₂.1 ha
  have e2 : st₁ = st₂ := alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr octetsOf_injective hst)
  have e3 : q₁ = q₂ := alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr
    (fun x y hxy => alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr octetsOf_injective hxy)) hq)
  have e5 : as₁ = as₂ := alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr u32_val_injective has)
  have e8 := sortedMap_injective u32Nat (·.val) u32Nat_injective u64_val_injective _ _ h₁.2 h₂.2 hz
  rw [e1, e2, e3, e5, e8, UScalar.eq_of_val_eq hm, UScalar.eq_of_val_eq hv, UScalar.eq_of_val_eq hr]

theorem implicationsOf_injective (x₁ x₂ : ctx.Implications) (h₁ : ImplInv x₁) (h₂ : ImplInv x₂)
    (h : implicationsOf x₁ = implicationsOf x₂) : x₁ = x₂ := by
  obtain ⟨i₁, s₁, n₁, t₁, y₁, p₁, w₁⟩ := x₁
  obtain ⟨i₂, s₂, n₂, t₂, y₂, p₂, w₂⟩ := x₂
  dsimp only [ImplInv] at h₁ h₂
  simp only [implicationsOf, JAM.Implications.mk.injEq] at h
  obtain ⟨hi, hs, hn, ht, hy, hp, hw⟩ := h
  have e2 := partialStateOf_injective _ _ h₁.1 h₂.1 hs
  have e4 : t₁ = t₂ := alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr transferOf_injective ht)
  have e5 : y₁ = y₂ := Option.map_injective octets32_injective hy
  have e6 := sortedSet_injective provOf provOf_injective _ _ h₁.2.1 h₂.2.1 hp
  have e7 := sortedSet_injective u32Nat u32Nat_injective _ _ h₁.2.2 h₂.2.2 hw
  rw [e2, e4, e5, e6, e7, UScalar.eq_of_val_eq hi, UScalar.eq_of_val_eq hn]

theorem ctxOf_injective (c₁ c₂ : ctx.AccCtx) (h₁ : CtxInv c₁) (h₂ : CtxInv c₂)
    (h : ctxOf c₁ = ctxOf c₂) : c₁ = c₂ := by
  obtain ⟨x₁, y₁⟩ := c₁
  obtain ⟨x₂, y₂⟩ := c₂
  dsimp only [CtxInv] at h₁ h₂
  simp only [ctxOf, Prod.mk.injEq] at h
  rw [implicationsOf_injective _ _ h₁.1 h₂.1 h.1, implicationsOf_injective _ _ h₁.2 h₂.2 h.2]

/-- $x_s$ is an account of $x$. In $\Psi_A$ this always holds: `psiARun` runs the code only when
    `accounts.get? s` has code, so $x_s$ is an account at the start, and no host function erases $x_s$
    (`eject` refuses $d = x_s$). A type invariant of the context: established by $\Psi_A$, preserved
    by every host function. -/
def SelfInv (x : ctx.Implications) : Prop := ((implicationsOf x).state.accounts.get? x.id.val).isSome = true

end Bridge.Acc
