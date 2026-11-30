import Spec.JamAccumulate.DispatchGas
import Spec.JamAccumulate.Dispatch
import PVM.Theorems.Termination

/-! # $\Psi_A$'s gas: what it uses and what its deferred transfers have paid

* `psiHFuel_gas_inv`, `psiM_gas_inv`: a gas-indexed context invariant, monotone in the gas and kept by
  every host call, holds of $\Psi_M$'s final context at some remaining gas $g'$ with gas used
  $u = \varrho - g'$.
* `psiA_gasUsed_le` (P1): $\Psi_A$ run with gas $g$ uses at most $g$.
* `psiA_xferW_le` (P2): $\sum_{t \in \mathbf{t}} (\mathsf{M}_T + t_g) \le u$ for $\Psi_A$'s deferred
  transfers $\mathbf{t}$ and gas used $u$: each transfer was paid for when `transfer` appended it
  (`dispatch_xferW`), in the regular context and so in the checkpoint copied from it
  (`dispatch_y`).
* `psiA_provisions_le`: $|\mathbf{p}| \le u$ for $\Psi_A$'s provisions, from `psiA_provisions_gas`
  ($3980 |\mathbf{p}| \le u$): `provide` charges at least $\mathsf{M}_\Aries = 3980$ before adding one
  (`dispatch_lists`). -/

namespace Spec.Acc

open JAM PVM

theorem psiHFuel_gas_inv {X : Type} (p : ByteArray) (P : X → Nat → Prop) (f : HostFn X)
    (hmono : ∀ x g g', g' ≤ g → P x g → P x g')
    (hf : ∀ h g ω μ x, P x g.toNat → P (f h g ω μ x).ctx (f h g ω μ x).gas.toNat) :
    ∀ n i gas ch ω μ x r, P x gas.toNat → psiHFuel p f n i gas ch ω μ x = some r →
      P r.ctx r.gas.toNat := by
  intro n
  induction n with
  | zero => intros; simp_all [psiHFuel]
  | succ n ih =>
    intro i gas ch ω μ x r hx hr
    simp only [psiHFuel] at hr
    have hle := psi_gas_le p i gas ch ω μ
    generalize hres : psi p i gas ch ω μ = res at hr hle
    have hx' : P x res.gas.toNat := hmono _ _ _ hle hx
    cases hst : res.status <;> simp only [hst] at hr
    case host h =>
      have hy := hf h.toNat res.gas res.regs res.mem x hx'
      generalize f h.toNat res.gas res.regs res.mem x = y at hr hy
      cases hys : y.status <;> simp only [hys] at hr
      case cont => exact ih _ _ _ _ _ _ _ hy hr
      all_goals (cases hr; exact hy)
    all_goals (cases hr; exact hx')

theorem psiHStar_gas_inv {X : Type} (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs)
    (μ : Memory) (x : X) (P : X → Nat → Prop) (f : HostFn X)
    (hmono : ∀ x g g', g' ≤ g → P x g → P x g')
    (hf : ∀ h g ω μ x, P x g.toNat → P (f h g ω μ x).ctx (f h g ω μ x).gas.toNat) (hx : P x gas.toNat) :
    P (psiHStar p i gas ch ω μ f x).ctx (psiHStar p i gas ch ω μ f x).gas.toNat := by
  unfold psiHStar
  cases hr : psiHFuel p f (runMeasure p i gas ch + 1) i gas ch ω μ x with
  | none => exact hx
  | some r => exact psiHFuel_gas_inv p P f hmono hf _ _ _ _ _ _ _ _ hx hr

/-- **Gas-indexed context invariants for $\Psi_M$.** -/
theorem psiM_gas_inv {X : Type} (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (x : X)
    (P : X → Nat → Prop) (f : HostFn X)
    (hmono : ∀ x g g', g' ≤ g → P x g → P x g')
    (hf : ∀ h g ω μ x, P x g.toNat → P (f h g ω μ x).ctx (f h g ω μ x).gas.toNat) (hx : P x gas.toNat) :
    ∃ g', P (psiM b i gas a f x).2.2 g' ∧ (psiM b i gas a f x).1 = gas.toNat - g' := by
  unfold psiM
  split
  · exact ⟨gas.toNat, hx, by simp⟩
  · rename_i p ω μ _
    have hc := psiHStar_gas_inv p i gas false ω μ x P f hmono hf hx
    unfold invocationResult psiH
    generalize psiHStar p i gas false ω μ f x = r at hc
    refine ⟨r.gas.toNat, ?_, ?_⟩ <;> (dsimp only; split <;> (try split) <;> first | exact hc | rfl)

/-- The invariant behind P2, for a run started with gas `G`: each dimension's transfers have cost at
    most what has been spent. -/
def XferInv (G : Nat) (c : AccCtx) (g : Nat) : Prop :=
  xferW c.1.xfers + g ≤ G ∧ xferW c.2.xfers + g ≤ G

theorem accHostFn_xferInv (env : AccEnv) (G : Nat) (h : Nat) (g : UInt64) (ω : Regs) (μ : Memory)
    (c : AccCtx) (hc : XferInv G c g.toNat) :
    XferInv G (accHostFn env h g ω μ c).ctx (accHostFn env h g ω μ c).gas.toNat := by
  rw [accHostFn_eq]
  dsimp only
  have hle := dispatch_gas_le env h g.toNat ω μ c
  have hg : (UInt64.ofNat (AccHost.dispatch env h g.toNat ω μ c).gas).toNat = (AccHost.dispatch env h g.toNat ω μ c).gas := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := g.toNat_lt; omega)
  rw [hg]
  have hx := dispatch_xferW env h g.toNat ω μ c
  obtain ⟨h1, h2⟩ := hc
  refine ⟨by omega, ?_⟩
  rcases dispatch_y env h g.toNat ω μ c with e | e <;> rw [e] <;> omega

theorem psiARun_xfer (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    xferW (psiARun params entropy st t s g inputs m).xfers ≤ (psiARun params entropy st t s g inputs m).gasUsed ∧
      (psiARun params entropy st t s g inputs m).gasUsed ≤ g := by
  unfold psiARun
  dsimp only
  split
  · simp [xferW]
  · split
    · simp [xferW]
    · rename_i c _ _
      let G := (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat
      have hG : G = min g (2 ^ 64 - 1) := by
        show (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = _
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      let x0 := initImplications st s t entropy m
      have h0 : XferInv G (x0, x0) G := by
        simp [XferInv, xferW, x0, initImplications]
      obtain ⟨g', hI, hu⟩ := psiM_gas_inv c 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩ (x0, x0) (XferInv G)
        (accHostFn { params, slot := t, entropy, inputs, code := c })
        (fun x g g' hle hx => ⟨by have := hx.1; omega, by have := hx.2; omega⟩)
        (fun h g ω μ x hx => accHostFn_xferInv _ G h g ω μ x hx) h0
      generalize psiM c 5 _ _ _ _ = r at hI hu ⊢
      obtain ⟨u, o, x, y⟩ := r
      dsimp only at hI hu ⊢
      obtain ⟨hx, hy⟩ := hI
      dsimp only at hx hy
      have hi : (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = min g (2 ^ 64 - 1) := hG
      rw [hi] at hu
      simp only [G, hi] at hx hy
      split <;> (try split) <;> (dsimp only; exact ⟨by omega, by omega⟩)

/-- **P1**: $\Psi_A$ run with gas $g$ uses at most $g$. -/
theorem psiA_gasUsed_le (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) : (psiA params entropy e t s g inputs).gasUsed ≤ g := by
  unfold psiA
  split
  · exact Nat.zero_le _
  · exact (psiARun_xfer ..).2

/-- **P2**: $\Psi_A$'s deferred transfers have cost at most the gas it used:
    $\sum_{t} (\mathsf{M}_T + t_g) \le u$. -/
theorem psiA_xferW_le (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    xferW (psiA params entropy e t s g inputs).xfers ≤ (psiA params entropy e t s g inputs).gasUsed := by
  unfold psiA
  split
  · simp [xferW]
  · exact (psiARun_xfer ..).1

/-- The invariant behind `psiA_provisions_le`, for a run started with gas `G`: in each dimension,
    $575 |\mathbf{t}| + 3980 |\mathbf{p}|$ is at most what has been spent (`dispatch_lists`). -/
def ListInv (G : Nat) (c : AccCtx) (g : Nat) : Prop :=
  575 * c.1.xfers.length + 3980 * c.1.provisions.size + g ≤ G ∧
    575 * c.2.xfers.length + 3980 * c.2.provisions.size + g ≤ G

theorem accHostFn_listInv (env : AccEnv) (G : Nat) (h : Nat) (g : UInt64) (ω : Regs) (μ : Memory)
    (c : AccCtx) (hc : ListInv G c g.toNat) :
    ListInv G (accHostFn env h g ω μ c).ctx (accHostFn env h g ω μ c).gas.toNat := by
  rw [accHostFn_eq]
  dsimp only
  have hle := dispatch_gas_le env h g.toNat ω μ c
  have hg : (UInt64.ofNat (AccHost.dispatch env h g.toNat ω μ c).gas).toNat = (AccHost.dispatch env h g.toNat ω μ c).gas := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := g.toNat_lt; omega)
  rw [hg]
  have hx := dispatch_lists env h g.toNat ω μ c
  obtain ⟨h1, h2⟩ := hc
  refine ⟨by omega, ?_⟩
  rcases dispatch_y env h g.toNat ω μ c with e | e <;> rw [e] <;> omega

theorem psiARun_provisions (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    Constants.CgasAriesconst * (psiARun params entropy st t s g inputs m).provisions.size ≤
      (psiARun params entropy st t s g inputs m).gasUsed := by
  show 3980 * _ ≤ _
  unfold psiARun
  dsimp only
  split
  · simp
  · split
    · simp
    · rename_i c _ _
      let G := (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat
      have hG : G = min g (2 ^ 64 - 1) := by
        show (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = _
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      let x0 := initImplications st s t entropy m
      have h0 : ListInv G (x0, x0) G := by
        simp [ListInv, x0, initImplications]
      obtain ⟨g', hI, hu⟩ := psiM_gas_inv c 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩ (x0, x0) (ListInv G)
        (accHostFn { params, slot := t, entropy, inputs, code := c })
        (fun x g g' hle hx => ⟨by have := hx.1; omega, by have := hx.2; omega⟩)
        (fun h g ω μ x hx => accHostFn_listInv _ G h g ω μ x hx) h0
      generalize psiM c 5 _ _ _ _ = r at hI hu ⊢
      obtain ⟨u, o, x, y⟩ := r
      dsimp only at hI hu ⊢
      obtain ⟨hx, hy⟩ := hI
      dsimp only at hx hy
      have hi : (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = min g (2 ^ 64 - 1) := hG
      rw [hi] at hu
      simp only [G, hi] at hx hy
      split <;> (try split) <;> (dsimp only; omega)

/-- $\Psi_A$'s provisions are paid for: each `provide` that adds one charges at least
    $\mathsf{M}_\Aries = 3980$, so $3980 |\mathbf{p}| \le u$. -/
theorem psiA_provisions_gas (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    Constants.CgasAriesconst * (psiA params entropy e t s g inputs).provisions.size ≤
      (psiA params entropy e t s g inputs).gasUsed := by
  unfold psiA
  split
  · simp
  · exact psiARun_provisions ..

/-- **Provisions ≤ gas used**: the number of provisions $\Psi_A$ adds is at most the gas it used. -/
theorem psiA_provisions_le (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    (psiA params entropy e t s g inputs).provisions.size ≤ (psiA params entropy e t s g inputs).gasUsed := by
  have := psiA_provisions_gas params entropy e t s g inputs
  have h : Constants.CgasAriesconst = 3980 := rfl
  rw [h] at this; omega

end Spec.Acc
