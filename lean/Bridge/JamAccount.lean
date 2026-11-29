import Generated.JamAccount.Funs
import Bridge.Bytes
import Bridge.Hash
import Bridge.JamCollections
import Spec.JamAccount

/-! # The Rust service account read as jam-lean's `JAM.ServiceAccount`

Every bridge here is logic-free (field by field), lossless and proved injective (CLAUDE.md,
"Bridges are part of the claim"):

* `key27`: a 27-octet state-key hash `[u8; 27]` as jam-lean's `List UInt8` (`key27_injective`);
* `accountOf`: a `ServiceAccount` field by field. Its two dictionaries are read through
  `Bridge.JamCollections.sortedMap` (the ofList exception), so `accountOf` is injective on accounts
  satisfying `AcctInv`, i.e. both dictionaries' keys strictly ascending (`accountOf_injective`).
  `AcctInv` is established and preserved by the `SortedMap` API
  (`Refines/JamCollections.lean`) and by every account operation (`Refines/JamAccount.lean`).
  Integer fields read as their `Nat` values, the code hash as its octets. -/

open Aeneas Aeneas.Std

namespace Bridge.Account

open jam_account Bridge.JamCollections

/-- A 27-octet state-key hash as jam-lean's octet sequence. -/
def key27 (a : Std.Array Std.U8 27#usize) : List UInt8 := a.val.map (fun b => UInt8.ofNat b.val)

theorem key27_injective : Function.Injective key27 := by
  intro a b h
  simp only [key27] at h
  exact Std.Array.ext a b ((Bridge.map_ofNat_inj a.val b.val).mp h)

/-- A request history (timeslots `u32`) as jam-lean's `List Nat`. -/
def slotsOf (t : List Std.U32) : List Nat := t.map (·.val)

theorem slotsOf_injective : Function.Injective slotsOf := by
  intro a b h
  exact List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) h

/-- A Rust account's dictionaries satisfy the `SortedMap` invariant. -/
def AcctInv (a : ServiceAccount) : Prop :=
  MapInv key27 a.entries ∧ MapInv octets32 a.preimages

/-- A Rust `ServiceAccount` as jam-lean's, field by field. -/
def accountOf (a : ServiceAccount) : JAM.ServiceAccount where
  entries := sortedMap key27 bytes a.entries
  preimages := sortedMap octets32 bytes a.preimages
  items := a.items.val
  octets := a.octets.val
  gratis := a.gratis.val
  codeHash := octets32 a.code_hash
  balance := a.balance.val
  supervisor := a.supervisor.val
  supervisorCreated := a.supervisor_created.val
  supervisorBalance := a.supervisor_balance.val
  minAccGas := a.min_acc_gas.val
  minMemoGas := a.min_memo_gas.val
  created := a.created.val
  lastAcc := a.last_acc.val
  parent := a.parent.val

theorem u32_ext {x y : Std.U32} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h
theorem u64_ext {x y : Std.U64} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

/-- `accountOf` is injective on accounts satisfying `AcctInv`. -/
theorem accountOf_injective (a b : ServiceAccount) (ha : AcctInv a) (hb : AcctInv b)
    (h : accountOf a = accountOf b) : a = b := by
  obtain ⟨e₁, p₁, i₁, o₁, g₁, c₁, b₁, s₁, sc₁, sb₁, ag₁, mg₁, cr₁, la₁, pa₁⟩ := a
  obtain ⟨e₂, p₂, i₂, o₂, g₂, c₂, b₂, s₂, sc₂, sb₂, ag₂, mg₂, cr₂, la₂, pa₂⟩ := b
  simp only [accountOf, JAM.ServiceAccount.mk.injEq] at h
  obtain ⟨he, hp, hi, ho, hg, hc, hbal, hs, hsc, hsb, hag, hmg, hcr, hla, hpa⟩ := h
  have := sortedMap_injective key27 bytes key27_injective bytes_injective e₁ e₂ ha.1 hb.1 he
  have := sortedMap_injective octets32 bytes octets32_injective bytes_injective p₁ p₂ ha.2 hb.2 hp
  have := octets32_injective hc
  subst_vars
  simp only [ServiceAccount.mk.injEq, true_and]
  exact ⟨u32_ext hi, u64_ext ho, u64_ext hg, u64_ext hbal, u32_ext hs, u32_ext hsc, u64_ext hsb,
    u64_ext hag, u64_ext hmg, u32_ext hcr, u32_ext hla, u32_ext hpa⟩

/-- The accounts dictionary $\mathbf{d}$: `sortedMap` over service ids and `accountOf`. -/
def accountsOf (d : jam_collections.SortedMap Std.U32 ServiceAccount) : JAM.Accounts :=
  sortedMap u32Nat accountOf d

/-- The invariant of an accounts dictionary: ascending ids, and every account's `AcctInv`. -/
def AccountsInv (d : jam_collections.SortedMap Std.U32 ServiceAccount) : Prop :=
  MapInv u32Nat d ∧ ∀ e ∈ d.val, AcctInv e.value

/-- `List.map f` is injective on lists whose elements satisfy `P`, when `f` is injective on `P`. -/
theorem map_injective_on {α β : Type} {f : α → β} (P : α → Prop)
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ l₁ l₂ : List α, (∀ x ∈ l₁, P x) → (∀ x ∈ l₂, P x) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b (h₁ a (by simp)) (h₂ b (by simp)) h.1,
      map_injective_on P hf l₁ l₂ (fun x hx => h₁ x (by simp [hx]))
        (fun x hx => h₂ x (by simp [hx])) h.2]

/-- `accountsOf` is injective on dictionaries satisfying `AccountsInv`. -/
theorem accountsOf_injective (d₁ d₂ : jam_collections.SortedMap Std.U32 ServiceAccount)
    (h₁ : AccountsInv d₁) (h₂ : AccountsInv d₂) (h : accountsOf d₁ = accountsOf d₂) : d₁ = d₂ := by
  have := congrArg Std.ExtTreeMap.toList h
  simp only [accountsOf] at this
  rw [sortedMap_toList _ _ d₁ h₁.1, sortedMap_toList _ _ d₂ h₂.1] at this
  apply alloc.vec.Vec.ext d₁ d₂
  refine map_injective_on (fun e => AcctInv e.value) ?_ _ _ h₁.2 h₂.2 this
  rintro ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ hv₁ hv₂ he
  simp only [entry, Prod.mk.injEq] at he
  rw [u32Nat_injective he.1, accountOf_injective v₁ v₂ hv₁ hv₂ he.2]

end Bridge.Account
