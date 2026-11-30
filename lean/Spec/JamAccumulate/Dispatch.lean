import Spec.JamAccumulate.Rest
import Spec.JamAccumulate.RestInv
import Spec.JamAccumulate.ProvideInv

/-! # jam-lean's accumulate host-call dispatch: context facts

The general host functions never touch their context; every accumulate host function keeps $x_s$
an account and never raises the total balance (`KeepsX`); only `checkpoint` changes $y$. These
facts, about jam-lean's definitions only, feed the handler simulation in
`Refines/JamAccumulate/Handler.lean`. -/

namespace Spec.Acc

open JAM PVM AccHost

/-! ## The general functions ignore their context -/

theorem writeValue_ctx {X Y : Type} (out : HostOut Y) (v : Except Unit (Option (List UInt8))) (o f l : Nat)
    (x : X) : writeValue { out with ctx := x } v o f l = { writeValue out v o f l with ctx := x } := by
  unfold writeValue
  cases v with
  | error u => rfl
  | ok v =>
    cases v with
    | none => dsimp only; split <;> rfl
    | some w => dsimp only; split <;> rfl

theorem charged_ctx {X : Type} (g gas : Nat) (ω : Regs) (μ : Memory) (x : X)
    (bodyX : HostOut X → HostOut X) (bodyU : HostOut Unit → HostOut Unit)
    (h : ∀ out : HostOut Unit, bodyX { out with ctx := x } = { bodyU out with ctx := x }) :
    charged g gas ω μ x bodyX = { charged g gas ω μ () bodyU with ctx := x } := by
  unfold charged
  split
  · rfl
  · exact h ⟨.cont, gas - g, ω, μ, ()⟩

theorem hostGas_ctx {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (x : X) :
    hostGas gas ω μ x = { hostGas gas ω μ () with ctx := x } := by
  unfold hostGas; exact charged_ctx _ _ _ _ _ _ _ (fun _ => rfl)

theorem hostGrowHeap_ctx {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (jam : ByteArray) (x : X) :
    hostGrowHeap gas ω μ jam x = { hostGrowHeap gas ω μ jam () with ctx := x } := by
  unfold hostGrowHeap
  generalize growHeapCore ω μ jam = t
  obtain ⟨a, b, h, w⟩ := t
  dsimp only
  exact charged_ctx _ _ _ _ _ _ _ (fun _ => rfl)

theorem hostFetch_ctx {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (cx : FetchContext) (x : X) :
    hostFetch gas ω μ cx x = { hostFetch gas ω μ cx () with ctx := x } := by
  unfold hostFetch; dsimp only
  exact charged_ctx _ _ _ _ _ _ _ (fun out => writeValue_ctx out _ _ _ _ x)

theorem hostLookup_ctx {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (self : ServiceAccount)
    (d : Accounts) (x : X) :
    hostLookup gas ω μ self d x = { hostLookup gas ω μ self d () with ctx := x } := by
  unfold hostLookup; dsimp only
  exact charged_ctx _ _ _ _ _ _ _ (fun out => writeValue_ctx out _ _ _ _ x)

theorem hostRead_ctx {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (self : ServiceAccount)
    (d : Accounts) (x : X) :
    hostRead gas ω μ self d x = { hostRead gas ω μ self d () with ctx := x } := by
  unfold hostRead; dsimp only
  exact charged_ctx _ _ _ _ _ _ _ (fun out => writeValue_ctx out _ _ _ _ x)

theorem hostInfo_ctx {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (self : ServiceAccount)
    (d : Accounts) (x : X) :
    hostInfo gas ω μ self d x = { hostInfo gas ω μ self d () with ctx := x } := by
  unfold hostInfo; dsimp only
  exact charged_ctx _ _ _ _ _ _ _ (fun out => writeValue_ctx out _ _ _ _ x)

/-! ## Keeping $x_s$ and the total -/

theorem storageWrite_weight (a : ServiceAccount) (k v : List UInt8) :
    weight (a.storageWrite k v) = weight a := by
  unfold ServiceAccount.storageWrite weight; dsimp only; split <;> split <;> rfl

theorem writeStep_keeps (X : Implications) (D : Nat) (k v : List UInt8)
    (hs : (X.state.accounts.get? X.id).isSome) : KeepsX X (writeStep X D k v).2 := by
  unfold writeStep
  cases hD : X.state.accounts.get? D with
  | none => exact keepsX_refl _ hs
  | some a =>
    dsimp only
    split
    · exact keepsX_refl _ hs
    · split
      · exact keepsX_refl _ hs
      · exact putAcct_keeps X D a _ hD (storageWrite_weight a k v) hs

theorem write_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (write gas ω μ c).ctx.1 := by
  rw [write_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · exact writeStep_keeps c.1 _ _ _ hs

theorem checkpoint_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (checkpoint gas ω μ c).ctx.1 := by
  rw [checkpoint_eq]; unfold charged
  split <;> exact keepsX_refl _ hs

theorem yield_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (yield gas ω μ c).ctx.1 := by
  rw [yield_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · exact ⟨rfl, hs, Nat.le_refl _⟩

theorem designate_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (designate env gas ω μ c).ctx.1 := by
  rw [designate_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · split
      · exact keepsX_refl _ hs
      · exact ⟨rfl, hs, Nat.le_refl _⟩

theorem assign_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (assign env gas ω μ c).ctx.1 := by
  rw [assign_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · split
      · exact keepsX_refl _ hs
      · split
        · exact keepsX_refl _ hs
        · split
          · exact keepsX_refl _ hs
          · exact ⟨rfl, hs, Nat.le_refl _⟩

theorem blessStep_keeps (x : Implications) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat))
    (hs : (x.state.accounts.get? x.id).isSome) : KeepsX x (blessStep x C mw vw rw o n as zs).2 := by
  have hid : (blessStep x C mw vw rw o n as zs).2.id = x.id := by
    unfold blessStep; dsimp only; repeat' split
    all_goals rfl
  have hacc : (blessStep x C mw vw rw o n as zs).2.state.accounts = x.state.accounts := by
    unfold blessStep; dsimp only; repeat' split
    all_goals rfl
  exact ⟨hid, by rw [hid, hacc]; exact hs, by rw [hacc]; exact Nat.le_refl _⟩

theorem bless_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (bless env gas ω μ c).ctx.1 := by
  rw [bless_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact blessStep_keeps c.1 _ _ _ _ _ _ _ _ hs
    · exact keepsX_refl _ hs

theorem eject_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (eject env gas ω μ c).ctx.1 := by
  rw [eject_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    obtain ⟨h1, h2⟩ := ejectStep_self c.1 (reg ω 7) env.slot hs
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨h1, h2, Nat.le_of_eq (ejectStep_total c.1 (reg ω 7) env.slot s hs')⟩

/-! ## $y$ is changed only by `checkpoint` -/

theorem write_y (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (write gas ω μ c).ctx.2 = c.2 := by
  rw [write_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem yield_y (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (yield gas ω μ c).ctx.2 = c.2 := by
  rw [yield_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem bless_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (bless env gas ω μ c).ctx.2 = c.2 := by
  rw [bless_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem assign_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (assign env gas ω μ c).ctx.2 = c.2 := by
  rw [assign_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem designate_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (designate env gas ω μ c).ctx.2 = c.2 := by
  rw [designate_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem new_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (new env gas ω μ c).ctx.2 = c.2 := by
  rw [new_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem upgrade_y (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (upgrade gas ω μ c).ctx.2 = c.2 := by
  rw [upgrade_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem transfer_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (transfer env gas ω μ c).ctx.2 = c.2 := by
  rw [transfer_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem eject_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (eject env gas ω μ c).ctx.2 = c.2 := by
  rw [eject_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem query_y (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (query gas ω μ c).ctx.2 = c.2 := by
  rw [query_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem solicit_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (solicit env gas ω μ c).ctx.2 = c.2 := by
  rw [solicit_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem forget_y (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (forget env gas ω μ c).ctx.2 = c.2 := by
  rw [forget_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem provide_y (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (provide gas ω μ c).ctx.2 = c.2 := by
  rw [provide_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

theorem supervisor_y (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : (supervisor gas ω μ c).ctx.2 = c.2 := by
  rw [supervisor_eq]; unfold charged
  dsimp only
  repeat' split
  all_goals rfl

/-! ## Dispatch -/

/-- Every host call keeps $x_s$ an account and never raises the total balance. -/
theorem dispatch_keeps (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) :
    KeepsX c.1 (dispatch env n gas ω μ c).ctx.1 := by
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact keepsX_refl _ hs
  · rw [hostGrowHeap_ctx]; exact keepsX_refl _ hs
  · rw [hostFetch_ctx]; exact keepsX_refl _ hs
  · rw [hostLookup_ctx]; exact keepsX_refl _ hs
  · rw [hostRead_ctx]; exact keepsX_refl _ hs
  · exact write_keeps gas ω μ c hs
  · rw [hostInfo_ctx]; exact keepsX_refl _ hs
  · exact bless_keeps env gas ω μ c hs
  · exact assign_keeps env gas ω μ c hs
  · exact designate_keeps env gas ω μ c hs
  · exact checkpoint_keeps gas ω μ c hs
  · exact new_keeps env gas ω μ c hs
  · exact upgrade_keeps gas ω μ c hs
  · exact transfer_keeps env gas ω μ c hs
  · exact eject_keeps env gas ω μ c hs
  · exact query_keeps gas ω μ c hs
  · exact solicit_keeps env gas ω μ c hs
  · exact forget_keeps env gas ω μ c hs
  · exact yield_keeps gas ω μ c hs
  · exact provide_keeps gas ω μ c hs
  · exact supervisor_keeps gas ω μ c hs
  · split <;> exact keepsX_refl _ hs

/-- Only `checkpoint` changes $y$, and only to $x$. -/
theorem dispatch_y (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    (dispatch env n gas ω μ c).ctx.2 = c.2 ∨ (dispatch env n gas ω μ c).ctx.2 = c.1 := by
  unfold dispatch
  split
  · left; rw [hostGas_ctx]
  · left; rw [hostGrowHeap_ctx]
  · left; rw [hostFetch_ctx]
  · left; rw [hostLookup_ctx]
  · left; rw [hostRead_ctx]
  · left; exact write_y gas ω μ c
  · left; rw [hostInfo_ctx]
  · left; exact bless_y env gas ω μ c
  · left; exact assign_y env gas ω μ c
  · left; exact designate_y env gas ω μ c
  · rw [checkpoint_eq]; unfold charged
    split
    · left; rfl
    · right; rfl
  · left; exact new_y env gas ω μ c
  · left; exact upgrade_y gas ω μ c
  · left; exact transfer_y env gas ω μ c
  · left; exact eject_y env gas ω μ c
  · left; exact query_y gas ω μ c
  · left; exact solicit_y env gas ω μ c
  · left; exact forget_y env gas ω μ c
  · left; exact yield_y gas ω μ c
  · left; exact provide_y gas ω μ c
  · left; exact supervisor_y gas ω μ c
  · left; split <;> rfl

/-- $F$ as a `HostFn`: `dispatch` with the gas read as a natural and returned as `UInt64`. -/
theorem accHostFn_eq (env : AccEnv) (n : Nat) (gas : UInt64) (ω : Regs) (μ : Memory) (c : AccCtx) :
    accHostFn env n gas ω μ c =
      let o := dispatch env n gas.toNat ω μ c
      ⟨o.status, UInt64.ofNat o.gas, o.regs, o.mem, o.ctx⟩ := rfl

end Spec.Acc
