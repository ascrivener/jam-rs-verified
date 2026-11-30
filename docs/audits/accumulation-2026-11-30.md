# Accumulation layer audit (independent, read-only)

_Audit date: 2026-11-30. Requested by the parent session; run by the binary-spike/hardening child, which wrote none of the audited code. Branch heads as listed under Scope. Fixes are tracked by the core and accumulation children._

**Scope:** theorem statements, hypotheses and bridges in:
- #119, #133, #128, #142, #151 and #153. The audit read #153's head `claude/accumulate-handler` @ 62cced7, which contains the whole stack. #133 was read at `claude/accumulate-types` @ d4eb8d4.
- The core child's `claude/acc-psi-a` @ a7cacb8: `psi_a_spec`, `acc_one_spec`, `OneOK`/`OneOKJ`, `RoundOK`, `SeqOK`, `GasFit`, `AccFits`/`SeqFits`.
- #147's `InvokeRefinesInv`/`InvBelow` (main).

**Method:** I read the statements against CLAUDE.md (Spec layer, bridges, honest hypotheses), jam-lean at the pin 224d892, and GP v0.8.1's gas constants. Nothing was built, so no Lean demo was machine-checked. The scenarios below are arithmetic or semantic arguments.

**Not yet present on `claude/acc-psi-a`:**
- the `acc_par_spec` and `acc_seq_spec` theorems (only their hypothesis definitions exist);
- any "AcctCap" row (on no branch).

So the findings on those are about the hypothesis definitions and the README plan.

---

## Major

### M1. `SeqOK` assumes `BalanceBound` on jam-lean's run directly, which makes `AccFits` and conservation unnecessary
**Where:** `claude/acc-psi-a`:
- `lean/Refines/JamAccumulate/SeqOK.lean:19-24`: `OneOKJ`, first conjunct;
- `:30-35`: `RoundOK` requires `OneOKJ` for every needed service;
- `:46-63`: `SeqOK` requires `RoundOK` every round;
- `lean/Spec/JamAccumulate/Fits.lean:41-77`: `AccFits`/`SeqFits`.

**Scenario:**
- `OneOKJ E T Rr F s` contains `∀ a, E.accounts.get? s = some a → BalanceBound (creditedState E s a (accInputs T Rr s)).accounts`. `SeqOK`'s docstring calls its contents physical capacity, the fetch bound, BalanceBound and i128 gas.
- An outer theorem that assumes `SeqOK` therefore assumes `BalanceBound` at every Ψ_A entry of jam-lean's run, outright.
- `AccFits` (supply < 2^64 at each round start), which was meant to carry that assumption and be discharged by conservation, then adds nothing. No lemma derives `SeqOK`'s BalanceBound part from `AccFits`.
- If both are kept as hypotheses, the theorem keeps holding even if conservation is never proved. The economic assumption also sits unlabelled inside what reads as a capacity bundle. That breaks the "hypotheses must be honest" rule and "no stronger than needed".

**Fix:**
- Drop `OneOKJ`'s first conjunct from `RoundOK`.
- Prove the small lemma `SeqFits … → ∀ round, ∀ s needed, BalanceBound (creditedState …)`. The credited total is at most `total E + Σ amounts of tBang to s`, which is at most `supply E t`, because `tBang` is a sub-list of `t` (`roundSplit`/`partitionXfers`).
- Then the outer theorem carries only `AccFits` for balances, and later conservation alone.
- Alternatively, keep the conjunct but give it its own README row saying it is the economic assumption, and name the lemma that will replace it.

### M2. The block-level XCap row doesn't imply what `OneOKJ`/`HInv` need, and no planned theorem carries it across Δ+ rounds
**Where:**
- `claude/accumulate-handler`, `README.md:96` (the `hcap : XCap` row, block-level wording). The same row is at `claude/acc-psi-a` `README.md:102`.
- `claude/acc-psi-a`, `SeqOK.lean:23-24`: `OneOKJ`'s third conjunct `a.entries.size + min (accGas …) (2^64−1) / 2193 < 2^64 − 1` for every account of the round's E.
- `PsiA.lean:540-541` (`psi_a_spec`'s `hcap`).

**Scenario:**
- (a) **The gas bound is wrong.** The row says every account has fewer than `usize::MAX − G_T/2193` entries, with "G_T the block's total accumulation gas (< 2^64)".
  - Δ+'s gas is `g = max(G_T, G_A·C + Σ χ_Z)` (`Spec.Acc.accPrep`). χ_Z holds u64 gas per always-accumulate service, so `g` is neither G_T nor below 2^64 in general.
  - Take `χ_Z = {s ↦ 2^64 − 1}`. Then s's Ψ_A runs with gas 2^64 − 1, and `OneOKJ` needs `entries < 2^64 − 1 − ⌊(2^64−1)/2193⌋ ≈ 2^64 − 8.4·10^15` for every account.
  - With G_T = 16.45·10^9 (GP v0.8.1), the README condition only gives `entries < 2^64 − 1 − 7.5·10^6`.
  - An account with 2^64 − 10^7 entries meets the README condition and violates `OneOKJ`.
- (b) **No cross-round lemma is planned.** `OneOKJ` is required at every round's E. Entries grow across Δ+ rounds (a service can run again via transfers, and solicit writes into other accounts).
  - Discharging the per-round term from the pre-state needs a lemma on jam-lean's run: storage entries added over Δ+ are at most the cumulative gas used divided by 2193, through `accPar`'s merge (`M`, `collectNew`) and provision integration.
  - No PR or row names that lemma.
  - (`dispatch_entries` gives it per host call, and `HInv` gives it within one Ψ_A. The cross-Ψ_A and cross-round step is missing.)

**Why it matters:** this is physical capacity, so the gap can't bite on a real machine. But the README states a specific end-to-end discharge that is false as written, and the statement-honesty rules apply.

**Fix:**
- State the block-level assumption with the real Δ+ gas: `entries < 2^64 − 1 − g/2193` with `g` from `accPrep`, or simply `< 2^63`, because `(2^64−1)/2193` is far below 2^63.
- Either name the planned cross-round lemma, or list the per-round `OneOKJ` entries term itself as the undischarged physical-capacity row.

---

## minor

### m1. The `EnvInv` row says "to be discharged by Ψ_A", but Ψ_A takes it as a hypothesis
**Where:**
- `claude/accumulate-handler`, `README.md:99`;
- `claude/acc-psi-a`, `PsiA.lean:538-539` (`psi_a_spec` `henv`), `SeqOK.lean:22` (`OneOKJ`'s second conjunct).

**Scenario:** `psi_a_spec` assumes `(Codec.varSeq AccumulateInput.encode inputs).length ≤ Usize.max` on jam-lean's values. `acc_one_spec`, `OneOK`, `RoundOK` and `SeqOK` lift it unchanged. So nothing discharges it: it ends up as a hypothesis on jam-lean's run.

**Fix:** reword the row as an undischarged physical-capacity bound on jam-lean's run, or plan its discharge. The inputs are at most the transfers plus digests of the round, each with a bounded encoding, so it follows from block bounds plus the transfer count's gas bound.

### m2. Preconditions rows are missing or duplicated on `claude/acc-psi-a`
**Where:** `claude/acc-psi-a`, `README.md`.

**Scenario:**
- **Missing rows** (each is a hypothesis of a theorem on the branch, or of the planned outer theorem):
  - `psi_a_spec`: `hfit`, `henv`, `hcap`;
  - `acc_one_spec`: `hf`, `hlen`;
  - `OneOK`/`OneOKJ`, `RoundOK`, `GasFit`, `SeqOK`, `AccFits`/`SeqFits`;
  - "AcctCap": the parent's brief names it, but no such row exists on any branch.
- **Duplicated rows:** `README.md:97-99` and `100-102` hold both the old and the extended `hself`/`hbal`/`hcap` rows. This looks like a rebase artefact; #153's own README has one copy of each.

**Fix:** add the rows (M1 and M2 decide their wording) and drop the stale duplicates before the PR opens.

### m3. No witness corollaries for `psi_a_spec`/`acc_one_spec`, and none for `HInv` satisfiability
**Where:**
- `claude/acc-psi-a`, `PsiA.lean:530` and `:962`;
- `claude/accumulate-handler`, `HandlerSim.lean:264` (`acc_handler_model`), `README.md:30,100`.

**Scenario:**
- `psi_a_spec` and `acc_one_spec` take parameter hypotheses `hinv : InvokeRefinesInv invI R`, `hok`, `hH`. There is no `_model` corollary, which CLAUDE.md requires: "a witness instance plus a corollary".
  - The pieces exist: `invokeRefinesInv_interp`, `memory_memOK` and `hashRefines_model`. A three-line `psi_a_model` would do.
- `acc_handler_model` witnesses only `hH`/`MemOK`. Nothing in #153 exhibits a state with `HInv env h g`, so `acc_handler_refines` is not visibly non-vacuous in that PR.
  - It is satisfiable: `psi_a_run_spec` builds one at `PsiA.lean:444-473`.

**Fix:** add `psi_a_model`/`acc_one_model`, and an `HInv_example` (an empty context at gas 0, or the Ψ_A initial state) in #153 or in psi-a.

---

## notes

### n1. The `HInv` row says how Ψ_A will establish it, and the actual proof uses different hypotheses
**Where:** `claude/accumulate-handler`, `README.md:100`.

**Scenario:** the row says Ψ_A establishes `HInv` "from the block-level XCap row, `BalanceBound` (conservation) and empty lists". `psi_a_run_spec` actually establishes it from:
- `hbal` (BalanceBound of the credited state);
- `henv`;
- the gas-dependent `hcap`;
- `SelfInv` from the credited account.

**Fix:** update the row once psi-a lands.

### n2. Planned conservation discharge of `AccFits`: plausible, with one dependency to state
**Scenario:**
- I looked for a supply increase within one Δ* round and found none in jam-lean's semantics.
- The obvious double count would be: supervisor A ejects S (A is credited with S's E-balance) while S, in the same round, debits itself into a deferred transfer.
- `discardIfBoth` (`JAM/Accumulation.lean:127`) drops S's outputs, including its transfers, because eject puts S in A's `modified` set and transfer marks `x_s` modified.
- So conservation depends on every balance-debiting host call marking `x_s` modified. The jam-lean helper at `JAM/Accumulate.lean:107` does that; the conservation theorem should state it as a lemma.
- The end-to-end assumption stays `BalanceBound` of the block's pre-state (Adam's D2). It is economic and not guaranteed by GP, which bounds only each balance. The block-level README should say so in those words.

### n3. `ghostMem` and `accHandlerFn`: no leak into claims
- No theorem statement mentions `ghostMem`; it appears only in `ghostMem_ok` and inside proofs.
- `accHandlerFn`'s `Classical.choose`, with the `else h` fallback, is pinned down under the invariant: `accHandlerFn_ctx` with `handler_ext` uses `ctxOf_injective` under `CtxInv`.
- `psi_a_spec`'s conclusion mentions only `accOutOf` and `JAM.psiA`.

---

## Checked and found sound
- **#147:**
  - `InvokeRefinesInv`, `InvBelow`, `InvBelow.mono`, `HostRefinesWithInv`;
  - `invokeRefines_of_inv` (instantiates `True`);
  - the gas given to `f` (`UInt64.ofNat g.val`) is the Rust gas;
  - the final state's invariant holds at `gas − used`.
- **`Spec.Pvm.StepSim`/`psiM_sim`:** the step agreement plus a downward-closed invariant suffices. `psi_gas_le` makes the next call's gas at most the previous remaining gas.
- **`HInv` terms:**
  - `dispatch_lists`/`dispatch_entries` constants match GP v0.8.1 in jam-lean: C_gasT 575, C_gasS 2193, C_gasWconst 2442, C_gasN 3855; 3980 = provide's constant.
  - `dpre_of_hinv` derives `hxf`, `hpv` and the `XCap` entries bound soundly. The modified set's bound comes from u32 keys and `h64`.
  - The bound covers all accounts, which is needed because solicit can write another account's requests.
- **Bridges:**
  - `envOf` is field by field and `envOf_injective` holds unconditionally. `EnvInv` is a predicate, not a bridge.
  - #133: `readyEntryOf`, `accStateOf`, `accStatOf`, `statEntryOf`, `outputOf`, `accResultOf` and `accErrorOf` are logic-free and lossless. `hashSet` reads through ofList only under `HashSetSorted`, which `HashSet::from_sorted` establishes, and injectivity is proved under the stated invariants.
  - jam-lean's `stats`/`outputs` are lists, so no ofList is involved there.
- **Hypotheses in #128, #142 and #151:**
  - #128's `henv` is shown non-restrictive by the `_env` corollaries.
  - `SelfInv` (eject, query) is needed because of `getD` versus `d[x_s]`.
  - `BalanceBound` (eject, transfer) is needed for the saturating u64 add.
  - `hxf`/`hpv` are discharged in the handler.
- **`acc_one_spec`:** the gas `min(accGas, 2^64−1)` agrees with jam-lean's `accOne` through `psiA_min`.
- **Arithmetic bounds:** `GasFit`'s `< 2^126` leaves headroom in i128. The `n = 0 ∨ …` round structure in `SeqOK`/`SeqFits` mirrors `accSeq_succ_eq`.
