# Findings: jam-lean's model against the Gray Paper v0.8.1

Places where the jam-rs-verified work found jam-lean's model and the Gray Paper v0.8.1 text to
disagree or leave a gap, beyond what jam-lean's own `docs/upstream-candidates.md` already records.
jam-lean's file belongs to the jam-lean project. Items here are relayed to Adam by @parent; nothing
here is filed upstream from this repository.

Sources: GP v0.8.1 LaTeX (`gavofyork/graypaper` tag `v0.8.1`, commit `b7044ad`), jam-lean at the
pinned commit `224d892`. No other JAM implementation was consulted.

## Accumulation (block-import item 2; found 2026-11-29)

An adversarial line-by-line cross-check of all 21 accumulate host functions, $\Psi_A$ and §12 found
no new disagreement in behaviour. The substantive differences are already jam-lean notes, and the
model matches them: A1, A19, A20, A40–A47, A61 and README note 16. The new items are minor:

| # | Where (paper; model) | What | Effect here |
|---|---|---|---|
| F1 | accumulation.tex:181, 386–388; `JAM.accumulate`, `accSeq` | $\Delta_+$'s gas is typed $\mathbb{N}_G$, but the block's $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} + \sum \chi_Z)$ can reach $2^{64}$ or more: the manager can bless two services with $2^{63}$ each. jam-lean keeps it unbounded (`Int`). A sibling of A61, which covers only $\Delta_1$'s per-service $g$. | The Rust's block-gas bookkeeping uses `u128` (D3, approved 2026-11-29). |
| F2 | accumulation.tex:188–189; `accSeq` | $i = \max(\mathbb{N}_{\lvert\mathbf{r}\rvert+1})$ subject to a gas bound is undefined when $\sum t_g + \sum f > g$. jam-lean takes $i = 0$ (`getLast?.getD 0`). It looks unreachable (gas used ≤ gas given), but is undocumented. | The Rust follows jam-lean. |
| F3 | pvm_invocations.tex:403–405, 676–683, 703–710, 778–784; `JAM.writeValue` | `fetch`, `lookup`, `read` and `info` compute $f$ and $l$ from $\lvert\mathbf{v}\rvert$ before branching on $\mathbf{v} = \varnothing$, and $\lvert\varnothing\rvert$ is not defined. jam-lean takes 0, so NONE never panics on an unwritable output buffer. This is the natural reading, but undocumented. | The Rust follows jam-lean. |
| F4 | accumulation.tex:236–252; `accPar` | The order in which $\Delta_*$ iterates the set $\mathbf{s}$ decides the order of the transfer inputs, so what `fetch` cases 14 and 15 return. jam-lean iterates in ascending order. That is README note 16, but upstream-candidates records only $\theta'$'s order (A46). | The Rust follows jam-lean. |
| F5 | accounts.tex:19–22; pvm_invocations.tex:189–192, 1004–1005, 1047; `psiA`, `transferCredit`, `eject` | Balances are typed $\mathbb{N}_B = \mathbb{N}_{2^{64}}$, but nothing addresses overflow at $\Psi_A$'s incoming-transfer credit, `transfer`'s immediate credit ($o = 0$) or `eject`'s credit. jam-lean's `Nat`s grow without bound (covered in general by A44), and `info` would then truncate with $\mathcal{E}_8$. | The Rust holds `u64` balances under the hypothesis `BalanceBound` (D2, Adam 2026-11-29): total balance below $2^{64}$. It is to be discharged by a conservation theorem about jam-lean's accumulation. |
| F6 | `ServiceAccount.minBalance`; `psiARun` | jam-lean uses the compile-time constants `Constants.Cbasedeposit`, `Citemdeposit`, `Cbytedeposit` and `Cmaxservicecodesize`, while `Params` carries the same parameters and `fetch` case 0 reports the `Params` values. No effect today, since `Params.full` and `Params.tiny` agree on them. | The Rust follows jam-lean (constants). |
| F7 | pvm_invocations.tex:895–900 (`new`, $\mathbf{d}'$); `AccHost.new` | **Observation, not a bug.** $\mathbf{d}'$ overrides both $\mathbf{d}'[i'] = \mathbf{a}$ and $\mathbf{d}'[s]$'s balance (or supervisor balance). If $i' = s$ the two overrides conflict and the paper does not say which wins. jam-lean inserts $\mathbf{a}$ and then overwrites it with $s$'s debited account, so the new account's threshold balance vanishes and the total balance falls. The case is unreachable in $\Psi_A$: on the registrar path $i' = \varphi_8 \notin \mathcal{K}(\mathbf{d})$ (else FULL) while $s \in \mathcal{K}(\mathbf{d})$; otherwise $i' = x_i$, and $x_i$ comes from check() (eq. `newserviceindex`), which returns an id absent from the accounts, both in $I$ and for each later $i^*$ (check() searches $\mathbf{d}$, which already excludes $i'$, so it can return $i'$ again only after wrapping through about $2^{32}$ taken ids). | The Rust mirrors jam-lean exactly. `Spec.Acc.newStep_inv` proves `new` never *increases* the total balance (equality needs the invariant "$x_i \notin \mathcal{K}(\mathbf{d})$", which $\Psi_A$ could later establish). Not filed upstream (Adam's call). |
| F8 | eq. `newserviceindex` (check); jam-lean `JAM.checkId`, `AccHost.new` | **The case GP leaves undefined** (same family as jam-lean's note A47, fuel exhaustion). With the id range full GP's check() does not terminate, so GP gives no answer; jam-lean's fuel bound picks one. GP's check() recurses until it finds a free id. jam-lean bounds the search by fuel ($|\mathbf{d}| + 1$ steps), and `checkId d 0 i = i` returns the last candidate unchecked. Once about $2^{32}$ ids in $[\mathsf{S}, \mathsf{S} + 2^{32} - 2^8 - \mathsf{S})$ are taken (a legal jam-lean state, since keys are `Nat`), $x_i$ or $i^*$ can be an existing account, and `new` overwrites it, marking only the payer modified. | **Conservation is affected** (this corrects the entry's first version, which said it was not). Concrete counterexample, sent to the parent: with the range full and entropy steering `nextFree` to the running service $j$, $j$'s `new` replaces $j$'s own account with a fresh one created this slot. That gives $j$ supervisor rights over an account $s$ with `supervisorCreated = slot`, and $j$ then moves $s$'s balance $A$ to itself. The merge keeps $s$ from $s$'s own run, so the round's total rises by $A - w_j > 0$. With GP's unbounded check there is no such path (where check() terminates). The conservation theorems therefore assume `Spec.Acc.BlockRoom`, which excludes exactly this case GP leaves undefined (decided final, Adam via the parent, 2026-11-30; upstream note jam-lean v0.8.1-A77): every Δ₁ run has room (`IdRoom`: $|\mathbf{d}| + 43 \le 2^{32} - 2^8 - \mathsf{S}$) wherever it calls a host function. Not filed upstream; jam-lean is another project (the parent relays to Adam). |

## Hashes (block-import item 5; found 2026-11-29)

No disagreement between jam-lean and the paper, and none between the Rust and jam-lean. Notes:

- **H1 (2026-11-29, note, no discrepancy).** jam-lean's Blake2b keeps the byte counter as a `Nat`
  and XORs `t / 2^64` into `v[13]`. The Rust passes a `u64` counter and leaves `v[13]` alone; the
  two agree because a slice has fewer than 2^64 octets (`compress_spec` takes `t : U64`, and
  `hash256_spec` covers every slice).
- **H2 (2026-11-29, Rust design).** A first draft of `block_at` tested `lo + j < |msg|`, which
  overflows (panics) for a slice within 128 octets of `usize::MAX`. It now tests `j < |msg| - lo`,
  so `hash256_spec` holds for every slice with no length hypothesis.
- **H3 (2026-11-29, Rust design).** A first SHA-512 draft built jam-lean's padded message in a
  `Vec`, which needs `|m| + 145 ≤ usize::MAX`; `Bridge.Sha512Refines` quantifies over every slice, so
  that draft could not witness it. The Rust now compresses full blocks in place and pads only the
  tail in a fixed buffer, and `sha512_spec` has no hypothesis.

## Outer accumulation Ψ_A (found 2026-11-30)

- **R1 (2026-11-30, Rust design, caught by the proof).** A first draft of `psi_a`
  (`crates/jam-accumulate/src/psi_a.rs`) summed the incoming transfers' amounts in `u64` before
  checking that the destination `s` has an account. jam-lean's `psiA` returns
  $\langle \mathbf{e}, \varnothing, [], \varnothing, 0, \varnothing \rangle$ without summing anything when
  $s \notin \mathcal{K}(\mathbf{d})$, so for a non-account destination with credits summing to $2^{64}$ or
  more the draft would have panicked (overflow) where jam-lean returns. Proving `psi_a_spec` required
  a sum bound that holds only for an existing account (it comes from `BalanceBound` of the credited
  state), which exposed the order. The Rust now checks the account first, as jam-lean does. No
  disagreement between jam-lean and the paper.

- **R2 (2026-11-30, model/GP observation).** jam-lean keeps an account's storage $\mathbf{s}$ and
  requests $\mathbf{l}$ in one dictionary keyed by 27 octets of $\mathcal{H}$ (GP §D.1), and carries
  $a_i = 2|\mathbf{l}| + |\mathbf{s}|$ through `storageWrite`, `requestSet` and `requestErase`. If a
  storage key and a request key collide and the stored value decodes as a slot list, `forget`
  (`requestErase`) removes an entry that contributed 1 to $a_i$ while taking 2 from it, so $a_i$ no
  longer bounds the number of entries (`FootprintInv`). The paper silently assumes no such collision.
  Every other account operation keeps `entries.size ≤ items` (`Spec.Acc.storageWrite_footprint`,
  `requestSet_footprint`, `requestErase_footprint` under `entries.size < items`), so the storage-entry
  cap (`AcctCap` row) assumes `FootprintInv` at every round's state as an undischarged hypothesis (no collision-resistance
  statement exists in Lean; the no-collision argument is informal motivation).
  Final (Adam, 2026-11-30): jam-lean keeps the merged entries map (GP's merklization permits holding
  only hashes, and a loaded state can't be classified), so the hypothesis stays. The GP-level gap is
  recorded as jam-lean upstream note v0.8.1-A79.

## Accumulation STF (found 2026-11-30)

- **F9 (2026-11-30, gap in GP v0.8.1; relayed to Adam by @parent).** The accumulation statistics can
  exceed their declared type, and what $\mathcal{E}$ serializes. GP declares
  $\mathbf{S} \in \mathbb{D}\langle\mathbb{N}_S \to (\mathbb{N}, \mathbb{N}, \mathbb{N}_G)\rangle$
  (accumulation.tex:414, eq. `accumulationstatisticsspec`), with $G(s) = \sum_{(s,u) \in \mathbf{u}} u$
  (accumulation.tex:437, eq. `accumulationstatisticsdef`). $\pi'_S$ copies $\mathbf{S}$ in as each
  record's accumulation field, also typed $(\mathbb{N}, \mathbb{N}, \mathbb{N}_G)$ (statistics.tex:106,
  166–167). The state serializes $\pi_S$ with $\mathcal{E}$ (merklization.tex:73), whose general
  natural encoding takes only naturals below $2^{64}$ (serialization.tex:33–40). Nothing in the
  paper bounds $G(s)$ below $2^{64}$:
  - $G(s)$ is bounded only by the block's gas,
    $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} + \sum_{x \in \mathcal{V}(\chi_Z)} x)$
    (accumulation.tex:386–388);
  - each $\chi_Z$ value lies in $\mathbb{N}_G$, and there can be up to $2^{32}$ such services, so
    $g$ can reach about $2^{96}$ (sibling of F1);
  - $G(s)$ also sums a service's gas use over every round of $\Delta_+$, and one service's
    $\Delta_1$ gas is itself unbounded in $\mathbb{N}_G$ (A61). So nothing in the paper excludes
    $G(s) \ge 2^{64}$, for example from a service blessed with $2^{64}-1$ gas in $\chi_Z$ that also
    accumulates digests or receives transfers in later rounds.

  $N(s)$ and $X(s)$ are counts of digests and transfers in one block. They are bounded by the block's
  contents and the transfers' minimum cost, but the paper states no bound either.

  jam-lean keeps all three as `Nat` (`JAM.AccStat`), so it is faithful to the paper's equations and
  inherits the gap.

  *Effect here:* the Rust `AccStat` holds `(u32, u32, u64)` (`crates/jam-accumulate/src/accumulation.rs`).
  `Refines.JamAccumulate.Stf.accumulate_spec` therefore assumes `AccStatsFit` (each entry of jam-lean's
  $\mathbf{S}$ has $N, X < 2^{32}$ and $G < 2^{64}$). Adam (2026-11-30) adopted a per-block state
  assumption `AccGasBound`: the block's accumulation gas
  $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} + \sum \chi_Z)$ is below $2^{32}$, checked by
  `check_state_inv`. $N$ follows from a ready-queue invariant and a parameter condition (proved:
  `Stf.accDigestsFit_of`). For $X$ and $G$, note that $G(s) \le g$ does *not* hold. `transfer`
  charges $\Omega_T + l$ to the sender (575 plus the transfer's gas), and $\Delta_+$ hands $l$ to the
  recipient as new budget in a later round. Gas thus circulates, and two services passing a transfer
  back and forth can each reach $G(s) \approx g^2/1150$. What holds is that every transfer dissipates
  at least 575 of the block's budget, so there are at most $g/575$ transfers, giving
  $X(s) \le g/575$ and $G(s) \le g + g \cdot \lfloor g/575 \rfloor$. Under `AccGasBound` these are
  below $2^{32}$ and $2^{64}$ respectively.

## Trace vectors (R4; found 2026-12-01)

The R4 harness (`crates/jam-vectors/tests/traces.rs`, `#[ignore]`) runs the v0.8.1 trace vectors
(jam-test-vectors PR #117 head `af66762`) through `jam_block::import_block` with the real crypto.
After fix R2 below, all 1000 steps of the eight traces import with the trace's post-state root, and
every state and block re-encodes exactly.

- **R1 (2026-12-01, Rust, stack depth; fixed by #203 and #205).** `jam_pvm::gas::run` (the
  block-cost simulation $\varrho^\Delta$, GP eq. (A.54)) recurses once per simulated instruction, with
  fuel $256 \cdot (\lvert\mathbf{c}\rvert - \imath + 2)$, and rustc does not reliably turn the tail
  call into a loop. A long enough basic block overflows the stack: the `fuzzy` trace overflows the
  default 2 MiB test-thread stack. Aeneas does not model stack depth, so no theorem covers this
  (README, "Stack exhaustion is not covered"). Decision (parent, 2026-12-01): the core child makes
  `run` iterative with its statement unchanged and sweeps for other input-driven recursion; R4 then
  drops its 1 GiB thread and runs on the default stack as the regression check. Landed: #203
  (`gas::run`) and #205 (`psi_h_run`, `host_loop::run`, `ready_order`) made them loops. R4 then
  ran all 1000 steps, with their round trips, on the default 2 MiB test-thread stack (no
  `RUST_MIN_STACK`), all passing. `acc_seq` is still recursive, once per accumulation round; no
  trace block overflowed it, so the harness has no large-stack thread. The README's "not covered"
  statement stays: the fix removes these depths, but no theorem bounds stack use.
- **R2 (2026-12-01, harness error, not a gap).** The first R4 run differed from the trace on one
  step, `fuzzy/00000074.bin`, in one storage value. That step's service fetches the encoded
  parameters (fetch kind 0) and stores an FNV-1a hash over them. The harness's `tiny081` had
  $\mathsf{W}_A = 64{,}000$ and $\mathsf{W}_I = 13{,}000{,}000$, copied from jam-difftest's
  "tiny-like" parameters, where jam-lean's `Params.tiny` has `Cmaxauthcodesize` = 196,608 and
  `Cmaxinputsize` = 13,791,360. Host-call and instruction traces of the Rust and of the pinned
  jam-lean (`de9fc64`) agreed in every register and gas value up to the load of the first byte
  where the two encodings differ. With jam-lean's values the step passes. Confirming check: the unmodified pinned jam-lean run with the old values (𝖶_A = 64,000, 𝖶_I = 13,000,000) produces the Rust's old value `70249c5bef3b7ce8` on that step, as `import_block`'s theorem predicts for those params. Lesson: the harness's
  `Params` must be jam-lean's field for field, since services can observe every field.
