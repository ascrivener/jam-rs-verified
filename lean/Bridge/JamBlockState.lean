import Generated.JamBlock.Funs
import Bridge.JamCodec
import Bridge.JamCollections
import Bridge.JamAccount
import Bridge.JamAccumulate
import Bridge.JamAccumulation
import Bridge.JamAssurances
import Bridge.JamAuthorization
import Bridge.JamDisputes
import Bridge.JamHistory
import Bridge.JamSafrole
import Bridge.JamStatistics
import JAM.State

/-! # The chain state σ: `Bridge.Block.stateOf`

The Rust `jam_block::state::State` (one field per component of σ) as jam-lean's `JAM.State`, field
by field, each through the bridge of the component crate that owns the field's type. Nothing is
computed: τ, χ's ids and the statistics go through `.val` (a `U32` as a `Nat`, lossless), so any
bound jam-lean's `State` needs on them is a theorem about the Rust result, not part of the bridge.

`stateOf_injective` holds under `StateInvR`, the representation invariants of the component types
(the order invariants each map, set and report bridge is injective under). There is one `StateInvR`
in the project, shared with the chain-invariant work, which proves it preserved by block import.
Its fields group into that work's R1–R5: R1 = `accounts` + `alwaysAcc`, R2 = `disputes`, R3 = `rho`,
R4 = `recent`, R5 = `ready` + `accumulated`; `serviceStats` is preserved by the statistics stage.

| `JAM.State` field | Rust field | bridge |
|---|---|---|
| `authPools` (α) | `auth_pools` | `pools` |
| `authQueue` (φ) | `auth_queue` | `pools` |
| `recent.history` (β_H) | `recent_history` | `Bridge.recentBlock` per entry |
| `recent.belt` (β_B) | `belt` | `Bridge.History.mmr` |
| `lastAccOut` (θ) | `last_acc_out` | `Bridge.Acc.outputOf` per entry |
| `pending` (γ_P) | `pending` | `alist` per key |
| `ringRoot` (γ_Z) | `ring_root` | `Bridge.bytes` |
| `sealKeys` (γ_S) | `seal_keys` | `Bridge.JamSafrole.sealKeys` |
| `accumulator` (γ_A) | `accumulator` | `Bridge.ticket` per ticket |
| `accounts` (δ) | `accounts` | `Bridge.accountsOf` |
| `eta` (η) | `eta` | `alist` per hash |
| `staging` (ι) | `staging` | `alist` per key |
| `active` (κ) | `active` | `alist` per key |
| `prev` (λ) | `prev` | `alist` per key |
| `avail` (ρ) | `avail` | `Bridge.availAssignments` |
| `tau` (τ) | `tau` | `.val` |
| `manager` (χ_M) | `manager` | `.val` |
| `assigners` (χ_A) | `assigners` | `.val` per core |
| `delegator` (χ_V) | `delegator` | `.val` |
| `registrar` (χ_R) | `registrar` | `.val` |
| `alwaysAcc` (χ_Z) | `always_acc` | `sortedMap u32Nat (·.val)` (as `Bridge.Acc.partialStateOf`) |
| `disputes` (ψ) | `disputes` | `disputesState` |
| `valStats` (π_V) | `val_stats` | `Bridge.vrec` per record |
| `valStatsLast` (π_L) | `val_stats_last` | `Bridge.vrec` per record |
| `coreStats` (π_C) | `core_stats` | `Bridge.crec` per record |
| `serviceStats` (π_S) | `service_stats` | `sortedMap u32Nat Bridge.srec` |
| `ready` (ω) | `ready` | `Bridge.Acc.readyEntryOf` per entry |
| `accumulated` (ξ) | `accumulated` | `Bridge.hashSet` per set |
-/

open Aeneas Aeneas.Std Result

namespace Bridge.Block

open Bridge Bridge.JamCollections Bridge.Account jam_block.state

/-- σ, field by field (table above). -/
def stateOf (s : State) : JAM.State where
  authPools := pools s.auth_pools.val
  authQueue := pools s.auth_queue.val
  recent := { history := s.recent_history.val.map recentBlock, belt := Bridge.History.mmr s.belt.val }
  lastAccOut := s.last_acc_out.val.map Bridge.Acc.outputOf
  pending := s.pending.val.map alist
  ringRoot := bytes s.ring_root
  sealKeys := Bridge.JamSafrole.sealKeys s.seal_keys
  accumulator := s.accumulator.val.map ticket
  accounts := accountsOf s.accounts
  eta := s.eta.val.map alist
  staging := s.staging.val.map alist
  active := s.active.val.map alist
  prev := s.prev.val.map alist
  avail := availAssignments s.avail.val
  tau := s.tau.val
  manager := s.manager.val
  assigners := s.assigners.val.map (·.val)
  delegator := s.delegator.val
  registrar := s.registrar.val
  alwaysAcc := sortedMap u32Nat (·.val) s.always_acc
  disputes := disputesState s.disputes
  valStats := s.val_stats.val.map Bridge.vrec
  valStatsLast := s.val_stats_last.val.map Bridge.vrec
  coreStats := s.core_stats.val.map Bridge.crec
  serviceStats := sortedMap u32Nat Bridge.srec s.service_stats
  ready := s.ready.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf)
  accumulated := s.accumulated.val.map hashSet

/-- The representation invariants of a Rust σ: the order invariants under which each component
    bridge is injective. Every one is established by the component type's checked constructor
    (`SortedMap`/`SortedSet`/`HashSet`/`HashDict` `from_sorted`) or decoder. -/
structure StateInvR (s : State) : Prop where
  /-- δ: ascending service ids, each account's dictionaries ascending. -/
  accounts : AccountsInv s.accounts
  /-- χ_Z: ascending service ids. -/
  alwaysAcc : MapInv u32Nat s.always_acc
  /-- π_S: ascending service ids. -/
  serviceStats : MapInv u32Nat s.service_stats
  /-- ψ: each of the four sets ascending. -/
  disputes : Bridge.StateInv s.disputes
  /-- ρ: every pending report's sets and dictionaries ascending (`ReportSorted`), and its encoding
      within a `usize` (`RhoInv`, which `assurances_spec` assumes). -/
  rho : RhoInv s.avail.val
  /-- β_H: every recent block's reported-packages map ascending. -/
  recent : ∀ b ∈ s.recent_history.val, MapInv octets32 b.reported
  /-- ω: every ready entry's report and dependency set ascending. -/
  ready : ∀ q ∈ s.ready.val, ∀ e ∈ q.val, Bridge.Acc.ReadyInv e
  /-- ξ: every accumulated set ascending. -/
  accumulated : ∀ x ∈ s.accumulated.val, Bridge.Acc.HashSetSorted x

private theorem vmap {α β : Type} {f : α → β} (hf : Function.Injective f) {a b : alloc.vec.Vec α}
    (h : a.val.map f = b.val.map f) : a = b :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hf h)

private theorem vmap_on {α β : Type} {f : α → β} (P : α → Prop)
    (hf : ∀ x y, P x → P y → f x = f y → x = y) {a b : alloc.vec.Vec α}
    (ha : ∀ x ∈ a.val, P x) (hb : ∀ x ∈ b.val, P x) (h : a.val.map f = b.val.map f) : a = b :=
  alloc.vec.Vec.ext _ _ (Bridge.Account.map_injective_on P hf _ _ ha hb h)

/-- `stateOf` is injective on states carrying `StateInvR`. -/
theorem stateOf_injective {s t : State} (hs : StateInvR s) (ht : StateInvR t)
    (h : stateOf s = stateOf t) : s = t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := s
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24, b25, b26, b27, b28⟩ := t
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hs
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ := ht
  have hs5 : RhoSorted a15.val := fun o ho a hoa => (hs5 o ho a hoa).1
  have ht5 : RhoSorted b15.val := fun o ho a hoa => (ht5 o ho a hoa).1
  simp only [stateOf, JAM.State.mk.injEq, JAM.Recent.mk.injEq] at h
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := h
  have L {α β : Type} {f : α → β} (hf : Function.Injective f) {a b : alloc.vec.Vec α}
      (h : a.val.map f = b.val.map f) : a = b := vmap hf h
  have e1 : a1 = b1 := alloc.vec.Vec.ext _ _ (pools_injective h1)
  have e2 : a2 = b2 := alloc.vec.Vec.ext _ _ (pools_injective h2)
  have e3 : a3 = b3 := vmap_on _ (fun x y hx hy => recentBlock_injective_of_inv hx hy) hs6 ht6 h3
  have e4 : a4 = b4 := alloc.vec.Vec.ext _ _ (Bridge.History.mmr_injective h4)
  have e5 : a5 = b5 := L Bridge.Acc.outputOf_injective h5
  have e6 : a6 = b6 := L alist_injective h6
  have e7 : a7 = b7 := bytes_injective h7
  have e8 : a8 = b8 := Bridge.JamSafrole.sealKeys_injective h8
  have e9 : a9 = b9 := L ticket_injective h9
  have e10 : a10 = b10 := accountsOf_injective _ _ hs1 ht1 h10
  have e11 : a11 = b11 := Std.Array.ext _ _ (List.map_injective_iff.mpr alist_injective h11)
  have e12 : a12 = b12 := L alist_injective h12
  have e13 : a13 = b13 := L alist_injective h13
  have e14 : a14 = b14 := L alist_injective h14
  have e15 : a15 = b15 := alloc.vec.Vec.ext _ _ (availAssignments_injective_of_sorted hs5 ht5 h15)
  have e18 : a18 = b18 := L Bridge.Acc.u32_val_injective h18
  have e21 : a21 = b21 := sortedMap_injective u32Nat (·.val) Bridge.Acc.u32Nat_injective
    Bridge.Acc.u64_val_injective _ _ hs2 ht2 h21
  have e22 : a22 = b22 := disputesState_injective_of_inv hs4 ht4 h22
  have e23 : a23 = b23 := L vrec_injective h23
  have e24 : a24 = b24 := L vrec_injective h24
  have e25 : a25 = b25 := L crec_injective h25
  have e26 : a26 = b26 := sortedMap_injective u32Nat srec Bridge.Acc.u32Nat_injective srec_injective
    _ _ hs3 ht3 h26
  have e27 : a27 = b27 := vmap_on (fun q => ∀ e ∈ q.val, Bridge.Acc.ReadyInv e)
    (fun x y hx hy hxy => vmap_on _ (fun e f he hf => Bridge.Acc.readyEntryOf_injective e f he hf)
      hx hy hxy) hs7 ht7 h27
  have e28 : a28 = b28 := vmap_on _ (fun x y hx hy => hashSet_injective_of_sorted hx hy) hs8 ht8 h28
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e18 e21 e22 e23 e24 e25 e26 e27 e28
  rw [UScalar.eq_of_val_eq h16, UScalar.eq_of_val_eq h17, UScalar.eq_of_val_eq h19,
    UScalar.eq_of_val_eq h20]
