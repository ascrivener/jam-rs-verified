import Spec.JamAccumulate.Accumulate

/-! # Characterisations of jam-lean's privileged accumulate host functions (GP v0.8.1 Appendix B)

`bless`, `assign` and `designate`, restated so the refinement proofs in
`Refines/JamAccumulate/Privileged.lean` never unfold jam-lean's definitions. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- Chunks of `k` octets: the `i`-th is `xs` from `k·i`, `k` long. -/
theorem chunks_eq (k : Nat) (xs : List UInt8) (n : Nat) :
    chunks k xs n = (List.range n).map fun i => (xs.drop (k * i)).take k := rfl

/-- $\mathbb{V}$, the valid validator key-set sizes. -/
theorem validKeyCount_eq (C z : Nat) :
    validKeyCount C z = (z % 3 == 0 && 2 ≤ z / 3 && z / 3 ≤ C) := rfl

/-- The privileged gas constants. -/
theorem priv_consts : Constants.CgasA = 1818 ∧ Constants.CgasBconst = 422 ∧ Constants.CgasBlinear = 20 ∧
    Constants.CgasDconst = 1100 ∧ Constants.CgasDlinear = 302 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CORE_eq : Result.CORE = 2 ^ 64 - 6 := rfl

/-- $\Omega_D$, `designate`. -/
theorem designate_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    designate env gas ω μ c =
      charged (1100 + reg ω 8 * 302) gas ω μ c fun out =>
        if !μ.rangeReadable (reg ω 7) (336 * reg ω 8) then panic out
        else if !validKeyCount env.params.coreCount (reg ω 8) || c.1.id ≠ c.1.state.delegator then
          r7 out Result.HUH
        else
          let ks := chunks 336 (μ.readN (reg ω 7) (336 * reg ω 8)) (reg ω 8)
          let st := { c.1.state with staging := ks }
          { out with regs := setR7 out.regs Result.OK, ctx := ({ c.1 with state := st }, out.ctx.2) } := by
  unfold designate
  simp only [readMem]
  by_cases h : μ.rangeReadable (reg ω 7) (336 * reg ω 8) <;>
    simp [h, r7, updX, charged, Constants.CgasDconst, Constants.CgasDlinear]

/-- $\Omega_A$, `assign`. -/
theorem assign_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    assign env gas ω μ c =
      charged 1818 gas ω μ c fun out =>
        if !μ.rangeReadable (reg ω 8) (32 * env.params.authQueueSize) then panic out
        else if reg ω 7 ≥ env.params.coreCount then r7 out Result.CORE
        else if c.1.id ≠ c.1.state.assigners.getD (reg ω 7) 0 then r7 out Result.HUH
        else if reg ω 9 ≥ 2 ^ 32 then r7 out Result.WHO
        else
          let q := chunks 32 (μ.readN (reg ω 8) (32 * env.params.authQueueSize)) env.params.authQueueSize
          let st := { c.1.state with authQueue := c.1.state.authQueue.set (reg ω 7) q,
                                     assigners := c.1.state.assigners.set (reg ω 7) (reg ω 9) }
          { out with regs := setR7 out.regs Result.OK, ctx := ({ c.1 with state := st }, out.ctx.2) } := by
  unfold assign
  simp only [readMem]
  by_cases h : μ.rangeReadable (reg ω 8) (32 * env.params.authQueueSize) <;>
    simp [h, r7, updX, charged, Constants.CgasA]

end Spec.Acc

namespace Spec.Acc

open JAM PVM AccHost

/-- `bless`'s new assigners: kept for $2^{64} - 1$, else $\mathsf{C}$ little-endian `u32`s at $\varphi_8$,
    each $2^{32} - 1$ keeping the old entry; `none` if unreadable. -/
def blessAs (μ : Memory) (a C : Nat) (old : List Nat) : Option (List Nat) :=
  if a = 2 ^ 64 - 1 then some old
  else (readMem μ a (4 * C)).map fun b =>
    (List.range C).map fun i =>
      if Num.decodeLE ((b.drop (4 * i)).take 4) = 2 ^ 32 - 1 then old.getD i 0
      else Num.decodeLE ((b.drop (4 * i)).take 4)

/-- `bless`'s new always-accumulate entries: kept for $2^{64} - 1$, else $n$ entries of 12 octets at
    $\varphi_{11}$; `none` if unreadable. -/
def blessZs (μ : Memory) (o n : Nat) (old : Std.ExtTreeMap Nat Nat) : Option (List (Nat × Nat)) :=
  if o = 2 ^ 64 - 1 then some old.toList
  else (readMem μ o (12 * n)).map fun b =>
    (chunks 12 b n).map fun e => (Num.decodeLE (e.take 4), Num.decodeLE (e.drop 4))

/-- `bless`'s decision and update once the reads succeed. -/
def blessStep (x : Implications) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat)) :
    Nat × Implications :=
  let p := x.state
  let m' := if mw = 2 ^ 64 - 1 then p.manager else mw
  let v' := if vw = 2 ^ 64 - 1 then p.delegator else vw
  let r' := if rw = 2 ^ 64 - 1 then p.registrar else rw
  let z : Std.ExtTreeMap Nat Nat := Std.ExtTreeMap.ofList zs
  let allowed : Bool := x.id == p.manager ||
    (m' == p.manager &&
     (List.range C).all (fun i => as.getD i 0 == p.assigners.getD i 0 || x.id == p.assigners.getD i 0) &&
     (v' == p.delegator || x.id == p.delegator) && (r' == p.registrar || x.id == p.registrar) &&
     z == p.alwaysAcc)
  if !allowed || (o ≠ 2 ^ 64 - 1 && z.size ≠ n) then (Result.HUH, x)
  else if ¬ (m' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧ r' < 2 ^ 32) then (Result.WHO, x)
  else (Result.OK, { x with state := { p with manager := m', assigners := as, delegator := v',
                                              registrar := r', alwaysAcc := z } })

/-- $\Omega_B$, `bless`. -/
theorem bless_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    bless env gas ω μ c =
      charged (422 + reg ω 12 * 20) gas ω μ c fun out =>
        match blessAs μ (reg ω 8) env.params.coreCount c.1.state.assigners,
              blessZs μ (reg ω 11) (reg ω 12) c.1.state.alwaysAcc with
        | some as, some zs =>
          let s := blessStep c.1 env.params.coreCount (reg ω 7) (reg ω 9) (reg ω 10) (reg ω 11) (reg ω 12) as zs
          { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) }
        | _, _ => panic out := by
  unfold bless charged blessAs blessZs blessStep
  simp only [Constants.CgasBconst, Constants.CgasBlinear]
  split
  · rfl
  · split
    · rename_i as zs hA hZ
      simp only [hA, hZ]
      simp only [r7, updX]
      repeat' split
      all_goals simp_all
    · rename_i hn
      split
      · rename_i as zs hA hZ; exact absurd (hn as zs hA hZ) id
      · rfl

end Spec.Acc
