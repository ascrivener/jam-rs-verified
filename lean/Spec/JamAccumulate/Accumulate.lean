import JAM.Accumulate

/-! # Characterisations of jam-lean's accumulate host functions (GP v0.8.1 Appendix B)

The refinement proofs in `Refines/JamAccumulate/Accumulate.lean` use only the lemmas here (and
those of `Spec/JamAccumulate/General.lean` and `Spec/JamAccount.lean`), never jam-lean's
definitions in `JAM/Accumulate.lean` directly. Each lemma restates a definition as the paper
writes it. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- The "own service" sentinel: $s$ for $2^{64} - 1$. -/
theorem tgt_eq (w s : Nat) : tgt w s = if w = 2 ^ 64 - 1 then s else w := rfl

/-- $x_s \in \{d, E(\mathbf{d}, d)\}$. -/
theorem mayModify_eq (x : Implications) (d : Nat) :
    mayModify x d = (x.id == d || x.id == effectiveSupervisor x.state.accounts d) := rfl

/-- $x$ with $\mathbf{d}[d] = a$ and $d \in x_\mathbf{w}$. -/
theorem putAcct_eq (x : Implications) (d : Nat) (a : ServiceAccount) :
    putAcct x d a = { x with state := { x.state with accounts := x.state.accounts.insert d a },
                             modified := x.modified.insert d } := rfl

/-- FULL's test: $a_t > a_b + a_{b'}$, $a_i \ge 2^{32}$ or $a_o \ge 2^{64}$. -/
theorem overFull_eq (a : ServiceAccount) :
    overFull a = (decide (a.minBalance > a.balance + a.supervisorBalance) || decide (a.items ≥ 2 ^ 32) ||
      decide (a.octets ≥ 2 ^ 64)) := rfl

theorem r7_eq (out : HostOut AccCtx) (v : Nat) : r7 out v = { out with regs := setR7 out.regs v } := rfl
theorem panic_eq (out : HostOut AccCtx) : panic out = { out with status := .panic } := rfl
theorem updX_eq (out : HostOut AccCtx) (x : Implications) :
    updX out x = { out with ctx := (x, out.ctx.2) } := rfl

/-- $\Omega_W$, `write`. -/
theorem write_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    write gas ω μ c =
      charged (Constants.CgasWconst + memGas Constants.CgasWkeylinear (reg ω 9) +
          memGas Constants.CgasWvallinear (reg ω 11)) gas ω μ c fun out =>
        match readMem μ (reg ω 8) (reg ω 9), readMem μ (reg ω 10) (reg ω 11) with
        | some k, some v =>
          match c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
          | none => r7 out Result.WHO
          | some a =>
            if !mayModify c.1 (tgt (reg ω 7) c.1.id) then r7 out Result.HUH
            else if overFull (a.storageWrite k v) then r7 out Result.FULL
            else r7 (updX out (putAcct c.1 (tgt (reg ω 7) c.1.id) (a.storageWrite k v)))
              (match a.storageGet k with
                | some old => old.length
                | none => Result.NONE)
        | _, _ => panic out := rfl

/-- `write`'s gas constants: $\mathsf{M}_{W,c} = 2442$, $\mathsf{M}_{W,k,\ell} = 3358$, $\mathsf{M}_{W,v,\ell} = 216$. -/
theorem write_consts :
    Constants.CgasWconst = 2442 ∧ Constants.CgasWkeylinear = 3358 ∧ Constants.CgasWvallinear = 216 :=
  ⟨rfl, rfl, rfl⟩

/-- $\Omega_C$, `checkpoint`: $y' \equiv x$, $\varphi'_7 \equiv \varrho'$. -/
theorem checkpoint_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    checkpoint gas ω μ c =
      charged 103 gas ω μ c fun out => { out with ctx := (c.1, c.1), regs := setR7 ω out.gas } := rfl

/-- $\Omega_{\text{♉}}$, `yield`. -/
theorem yield_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    yield gas ω μ c =
      charged 98 gas ω μ c fun out =>
        match readMem μ (reg ω 7) 32 with
        | none => panic out
        | some h => r7 (updX out { c.1 with yield := some h }) Result.OK := rfl

/-- `AccHost.readMem` is the general functions' `readMem`. -/
theorem accReadMem_eq (μ : Memory) (o n : Nat) :
    readMem μ o n = if μ.rangeReadable o n then some (μ.readN o n) else none := rfl

/-- The result constants $\mathrm{OK} = 0$, $\mathrm{WHO} = 2^{64} - 4$, $\mathrm{FULL} = 2^{64} - 5$,
    $\mathrm{HUH} = 2^{64} - 9$ (GP Appendix B). -/
theorem OK_eq : Result.OK = 0 := rfl
theorem WHO_eq : Result.WHO = 2 ^ 64 - 4 := rfl
theorem FULL_eq : Result.FULL = 2 ^ 64 - 5 := rfl
theorem HUH_eq : Result.HUH = 2 ^ 64 - 9 := rfl

end Spec.Acc
