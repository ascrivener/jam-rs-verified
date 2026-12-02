# jam-accumulate: the general host functions (GP v0.8.1 Appendix B.6)

The second layer of block-import item 2 (accumulation and its host calls). It covers the six general
host functions that $\Psi_A$ offers an accumulating service: `gas`, `fetch` (accumulate context),
`lookup`, `read`, `info` and `grow_heap`. The accumulate-only functions (`write`, `bless`, `new`,
`transfer`, …), the handler, $\Psi_A$ and the STF come in later layers.

| Rust (`crates/jam-accumulate/src/host/general.rs`) | jam-lean (`JAM/Host/General.lean`, `JAM/Accumulate.lean`) | Theorem (`lean/Refines/JamAccumulate/General.lean`, namespace `Refines.JamAccumulate`) |
|---|---|---|
| `mem_gas` | `memGas` ($\mathcal{G}(L, \ell)$), or `None` at $\ge 2^{64}$ | `mem_gas_spec` (every $L < 2^{20}$) |
| `charge` | `charged`'s test $\varrho < g$ | `charge_spec`, `charged_of_charge` |
| `range_readable`, `range_writable`, `read_mem` | `Memory.rangeReadable`, `rangeWritable`, `AccHost.readMem` | `range_readable_spec`, `range_writable_spec`, `read_mem_spec` |
| `write_value` | `writeValue` (the shared tail: $f$, $l$, NONE or $\lvert\mathbf{v}\rvert$, the write) | `write_value_spec` |
| `host_gas` | `hostGas` ($\Omega_G$) | `host_gas_spec` |
| `fetch_gas`, `fetch_value`, `host_fetch` | `Constants.CgasY`, `fetchValue`, `hostFetch` ($\Omega_Y$, accumulate context) | `fetch_gas_spec`, `fetch_value_spec`, `host_fetch_spec` (witness `host_fetch_no_inputs`) |
| `named_account` | `namedAccount` | `named_account_spec`, `named_account_inv` |
| `host_lookup` | `hostLookup` ($\Omega_L$) | `host_lookup_spec` |
| `host_read` | `hostRead` ($\Omega_R$) | `host_read_spec` (witness `host_read_model`; with the proved Blake2b, `host_read_blake2b`) |
| `info_value`, `host_info` | `infoValue`, `hostInfo` ($\Omega_I$) | `info_value_spec`, `host_info_spec` |
| `heap_bounds`, `count_writable`, `host_grow_heap` | `heapBounds`, `hostGrowHeap` ($\Omega_{\text{♊}}$) | `heap_bounds_spec`, the `Mem` contract's `count_writable_pages` clause (`Bridge.Pvm.MemOK`), `host_grow_heap_loop_spec`, `host_grow_heap_spec` |

**The memory is a parameter.** Each host function is generic over `M: jam_pvm::mem::Mem`. Each
theorem holds for **every** instance `inst` and representation relation `R` that meets the contract
`Bridge.Pvm.MemOK inst R`. Given `R m μ`, the function returns without panicking, its exit reason, gas
and registers are jam-lean's, and its memory represents jam-lean's (`Agrees R r o`). The page memory
meets the contract (`Refines.JamPvm.memory_memOK`); a recompiler's native region will too, with no
change to these proofs. The general functions carry no context, so jam-lean's `X` is `()`.

**Hypotheses** (all in README's preconditions table):
- `hok : MemOK inst R`, per memory instance. Satisfiable: `memory_memOK` (the page memory), applied in
  `host_read_model`.
- `AcctInv this`, `AccountsInv d` (`lookup`, `read`): type invariants, as in jam-account; `info` needs
  only `MapInv u32Nat d`.
- `HashRefines hs.hash256` (`read`, for the storage key), on the `jam_hash::Blake2b256` instance:
  discharged for the proved `jam_hash::Blake2b` by `host_read_blake2b`; also satisfiable,
  `host_read_model`.
- `h64 : 2^32 < usize::MAX` (`lookup`, `read`): the 64-bit target, as for jam-pvm. It discharges
  jam-account's `hk` for `read`'s storage key (`usize_max_of_h64`; the key comes from PVM memory, so
  it has at most $2^{32}$ octets).
- `hin` (`fetch`): the encoding $\mathcal{E}(\updownarrow\mathbf{i})$ of the accumulation inputs fits
  in `usize`. This is a physical bound, since `Vec` growth fails past `usize::MAX` in Aeneas's model.
  It is to be discharged at block-import assembly: the inputs come from work reports, whose size the
  reports transition bounds ($\mathsf{W}_R$), and from deferred transfers, whose memos have fixed size.
  `host_fetch_no_inputs` shows it holds (no inputs).

**What these theorems do not prove.**
- Nothing about the accumulate-only host functions, the dispatch by index, $\Psi_A$ or the STF.
- `grow_heap` writes the pages through `Mem::set_page`, one per page. Nothing here bounds that cost
  beyond the $2^{20}$ pages of the address space.
- Nothing about the hash beyond `HashRefines`.

**Bug the proof caught.** The first `mem_gas` computed $L\lfloor\ell/1024\rfloor + \lceil L(\ell \bmod
1024)/1024\rceil$ in `u64`, which is safe only for $L < 2^{10}$. `read` charges $L = 1736$, so for
$\varphi_9 \gtrsim 2^{63.2}$ the Rust overflowed (panic) where GP says out of gas. `mem_gas` now returns
`None` exactly when $\mathcal{G}(L, \ell) \ge 2^{64}$. It is proved for every $L < 2^{20}$, and the test
`read_huge_key_length_is_out_of_gas` checks that path alone.

**Page count (was a known hot spot; fixed 2026-12, `docs/profiling-2026-12.md`).** jam-lean's
$h = a + \lvert\{p \in [a, b) : \mu \text{ page } p = W\}\rvert$ used to take one `Mem::writable`
query per page of $[a, b)$, up to $2^{20}$ per `grow_heap` call (16 % of `import_block` on the v0.8.1
traces). The count is now a `Mem` method, `count_writable_pages(a, b)`, and `count_writable` calls it:
- the page memory walks its permission directories and skips each empty one (1024 pages at a time):
  `Refines.JamPvm.count_writable_pages_loop_spec` (from `MemInv`, read through `permAt`);
- the native memory loops over its page table: `Refines.JamRecompRt.native_count_loop_spec`.
The `Mem` contract `Bridge.Pvm.MemOK` gained the matching clause (for `b ≤ 2^20`: the count is jam-lean's
number of W pages), proved for every instance (`memory_memOK`, `native_memOK`, `ghostMem_ok`), and
`host_grow_heap_spec` uses it instead of a loop proof. The `set_page` loop still makes the whole
`host_grow_heap` too deep for the Lean interpreter's stack, so the difftest checks its parts:
`acc_bounds` for `heap_bounds`, and `acc_count` for `count_writable` on a small window and on a wide
one (up to all $2^{20}$ pages, crossing empty directories). `host_grow_heap_spec` covers the whole call.

**Difftest** (`crates/jam-difftest/src/accumulate.rs`, `lean/DiffTest/JamAccumulate.lean`):
- `acc_host` runs `gas`, `fetch`, `lookup`, `read` and `info` on a three-page memory. The cases:
  - registers biased to addresses in the window, with small offsets and lengths;
  - accounts built by storage writes and preimages, so lookups and reads both hit and miss;
  - `fetch` over cases 0, 1, 14, 15 and unknown cases, with transfer and operand inputs.

  Each case compares the exit reason, the gas, the registers and 16 octets at the output address.
- `acc_bounds` and `acc_count` are described above.

## Ψ_M as a parameter: `Invoke` (early, ahead of Ψ_A)

| Rust (`crates/jam-accumulate/src/invoke.rs`) | Lean (`lean/Refines/JamAccumulate/Invoke.lean`) |
|---|---|
| `trait Invoke<M: Mem> { fn invoke<H: Host<M>>(&mut self, b, i, gas, a, host) -> (u64, InvOutput) }` | the contract `InvokeRefines inv R` |
| `Interp` (calls `jam_pvm::psi_m::psi_m`) | `invokeRefines_interp (h64)` : `InvokeRefines Interp memRel` |

Accumulation will run service code through any `Invoke` instance. **`InvokeRefines inv R`** is
`Refines.JamPvm.psi_m_spec`'s postcondition, stated for every instance. Take any handler `inst` that
refines a jam-lean host function `f` over the instance's memory, through its representation relation
`R` (`HostRefinesWith`), with `f` never increasing gas. Then `invoke` returns jam-lean's
$\Psi_M(f, b, i, gas, a, x)$: the gas left, the output (through `invOutputOf`) and the handler's
context. The instance's own new value (`self`) is unconstrained.

The interpreter meets the contract (`invokeRefines_interp`), so a theorem that assumes
`InvokeRefines` is not vacuous. The recompiler is meant to be a second witness over its native
memory. No theorem assumes `InvokeRefines` yet: Ψ_A will.

## The context and `write`, `checkpoint`, `yield` (PR3)

| Rust (`crates/jam-accumulate/src/`) | jam-lean (`JAM/Accumulate.lean`) | Theorem (`lean/Refines/JamAccumulate/Accumulate.lean`) |
|---|---|---|
| `ctx::PartialState`, `Implications`, `AccCtx` | `PartialState`, `Implications`, `AccCtx` | bridges `Bridge.Acc.partialStateOf`, `implicationsOf`, `ctxOf` (injective under `CtxInv`) |
| `Clone` for the context, `ServiceAccount`, `DeferredTransfer`, `SortedMap`, `SortedSet` | ($y' \equiv x$ copies) | `cloneId_implications` (and the `CloneId` lemmas it uses): every clone returns its argument |
| `SortedMap::get_mut` (jam-collections) | `ExtTreeMap.insert` on write-back | `Refines.JamCollections.sortedMap_get_mut_spec` |
| `host::accumulate::tgt`, `may_modify` | `AccHost.tgt`, `mayModify` | `tgt_spec`, `may_modify_spec` |
| `write_checked`, `host_write` | `AccHost.write` ($\Omega_W$) | `write_checked_spec` (as `Spec.Acc.writeStep`), `host_write_spec` (witness `host_write_model`; with the proved Blake2b, `host_write_blake2b`) |
| `host_checkpoint` | `AccHost.checkpoint` ($\Omega_C$) | `host_checkpoint_spec` |
| `host_yield` | `AccHost.yield` ($\Omega_{\text{♉}}$) | `host_yield_spec` |

Each host function takes the context `c : AccCtx` by `&mut`. Each theorem says: the exit reason, gas,
registers and memory agree with jam-lean's, and `ctxOf` of the new context is jam-lean's new context
(`AgreesAcc`). It also returns `CtxInv` of the new context.

**Bridges** (`lean/Bridge/JamAccumulate.lean`), all field by field:
- `octetsOf` (staging keys, queue hashes) and `provOf` (a provision as `(service, blob)`) are injective.
- The accounts and the always-accumulate map are read through `sortedMap`.
- The modified set and the provisions are read through `sortedSet`, under the ofList exception. The
  provisions are a `Vec<Provision>` kept strictly ascending in jam-lean's lexicographic order (a
  `Provision` is not `Copy`, so it cannot be a jam-collections key).
- `ctxOf_injective` holds under `CtxInv`.

**`write`** checks before it commits, so nothing is undone. It uses jam-account's
`storage_write_counts` (the footprint, or "does not fit"), then the threshold comparison
$a_t > a_b + a_{b'}$ in `u128` (parent-approved, commented at the site), then `get_mut` and
`storage_commit`, then the modified-set insert. WHO covers both $d \ge 2^{32}$ and an absent account.

**Hypotheses:**
- `CtxInv` is a type invariant that every theorem returns.
- `XCap c.x` is physical capacity: each account's storage, and the modified set, can grow by one.
- `HashRefines`, on the `jam_hash::Blake2b256` instance: discharged for the proved `jam_hash::Blake2b`
  (`host_write_blake2b`), and satisfiable at `Bridge.model` (`host_write_model`).
- `h64` is the 64-bit target. It discharges jam-account's `hk` for `write`'s key.

**Not proved here:**
- the other accumulate host functions;
- Ψ_A's construction of the initial context (where `CtxInv` will be established);
- the collapse of $(x, y)$ at the end of Ψ_A.

**Difftest** (`acc_ctx`):
- `write`, `checkpoint` and `yield` run on contexts with up to four accounts. Supervisors, balances
  and gratis offsets are varied, so WHO, HUH, FULL, NONE and previous-length results all occur, and
  the key and value are placed in memory.
- Each case compares the exit reason, gas, registers, a memory window, and a digest of the context:
  $x$'s modified services, its yield, each account's footprint, and $y$'s accounts and modified
  services.

## The privileged functions `bless`, `assign`, `designate` (PR4)

| Rust (`crates/jam-accumulate/src/host/accumulate.rs`) | jam-lean (`JAM/Accumulate.lean`) | Theorem (`lean/Refines/JamAccumulate/Privileged.lean`) |
|---|---|---|
| `host_bless` | `AccHost.bless` ($\Omega_B$) | `host_bless_spec` (any environment: `host_bless_env`) |
| `host_assign` | `AccHost.assign` ($\Omega_A$) | `host_assign_spec` (`host_assign_env`) |
| `host_designate` | `AccHost.designate` ($\Omega_D$) | `host_designate_spec` (`host_designate_env`) |
| `mul_gas`, `valid_key_count`, `chunks32`, `chunks336`, `get_or_zero` | gas products, $\mathbb{V}$, `chunks` | `mul_gas_spec`, `valid_key_count_spec`, `chunks336_spec`, `get_or_zero_spec` |
| `decode_assigners`, `decode_always`, `bless_assigners`, `bless_always` | `bless`'s reads (`Spec.Acc.blessAs`, `blessZs`) | `bless_assigners_spec`, `bless_always_spec` |
| `maps_equal`, `assigners_ok`, `bless_allowed`, `bless_refused`, `not_service_ids` | `bless`'s checks (`Spec.Acc.blessStep`) | `maps_equal_spec`, `bless_allowed_spec`, `bless_refused_spec`, `not_service_ids_spec` |

Each theorem has the same shape as PR3's: `AgreesAcc` with jam-lean's result and `CtxInv` of the new
context. The parameters are `jam_work::Params`. `henv : env.params = Bridge.Work.paramsOf params` only
says which environment the parameters come from: the `_env` corollaries apply each theorem to every
environment with those parameters, so `henv` is not a restriction.

**`bless`** is restated in `Spec.Acc.bless_eq`. The two reads (`blessAs`, `blessZs`) are followed by
`blessStep`, the HUH / WHO / OK decision. The Rust has no early return inside loops, so the
per-core checks (`assigners_ok`) and the map comparison (`maps_equal`) run to the end with a flag.
The new always-accumulate map is built by inserting each decoded entry in order. A later entry for
the same service replaces an earlier one, as jam-lean's `ofList` does. When the entry count differs
from the map's size (a duplicate), the result is HUH, as in jam-lean.

**`assign`** writes core $\varphi_7$'s queue and assigner only where the vectors have that entry, as
jam-lean's `List.set` does. The core-count check comes first, so within the bound the entry exists
whenever the context was built with one entry per core.

**`designate`** computes $336 \cdot \varphi_8$ with `mul_gas`. A product of $2^{64}$ or more is never
readable, so the result is a panic, as in jam-lean (`not_readable_of_large`).

**Hypotheses:** none new. They are `MemOK`, `CtxInv` (returned), `h64`, and `henv` (a choice, as
above). The capacity bounds the reads need come from the gas charge and `h64`.

**Not proved here:**
- the remaining accumulate host functions (`new`, `upgrade`, `transfer`, `eject`, `query`,
  `solicit`, `forget`, `provide`);
- that the Ψ_A context has one assigner and one queue per core (jam-lean does not assume it either).

**Difftest** (`acc_priv`):
- `bless`, `assign` and `designate` run with 1–3 cores and queue sizes 1–3.
- The manager, delegator, registrar and assigners are often $x_s$, so both the manager path and the
  non-manager path of `bless` are reached. The blobs `bless` reads are often the current values,
  "keep" ($2^{32} - 1$), a reversed or duplicated map, or an entry count one too high.
- Each case compares the exit reason, gas, registers, and the privileges, staging keys and queue
  afterwards.
- Each case rebuilds memory pages in the generated Lean, and `designate`'s keys are at least 2016
  octets. So CI runs 125 cases (the nightly full run 1250). The keys are zero except 4 octets each,
  and are placed in a quarter of `designate`'s cases.

## The account functions `new`, `upgrade`, `supervisor`, `eject` (PR5)

| Rust (`crates/jam-accumulate/src/host/accumulate.rs`) | jam-lean | Theorem (`lean/Refines/JamAccumulate/Account.lean`) |
|---|---|---|
| `host_upgrade` | `AccHost.upgrade` ($\Omega_U$) | `host_upgrade_spec`; with the invariants `host_upgrade_keeps` |
| `host_supervisor` | `AccHost.supervisor` ($\Omega_V$) | `host_supervisor_spec`; `host_supervisor_keeps` |
| `host_new` | `AccHost.new` ($\Omega_N$) | `host_new_spec` (witness `host_new_model`, any environment `host_new_env`); `host_new_keeps` |
| `host_eject` | `AccHost.eject` ($\Omega_J$) | `host_eject_spec` (assumes and returns `SelfInv`, `BalanceBound`) |
| `check_id`, `new_pay`, `new_ids`, `new_refused`, `eject_refused` | `checkId`, `new`'s and `eject`'s checks | `check_id_loop_spec`, `new_pay_spec`, `new_ids_spec`, `new_refused_spec`, `eject_refused_spec` |

The Spec restatements are in `lean/Spec/JamAccumulate/Account.lean` (`upgradeStep`, `supervisorStep`,
`newStep`, `ejectStep`).

**`BalanceBound`** (`lean/Spec/JamAccumulate/Balance.lean`, Adam's D2) is the total of every
account's balance and supervisor balance below $2^{64}$. `total_insert`, `total_erase` and
`weight_two_le_total` relate the total to map updates. On jam-lean's side:
- `ejectStep_total`: `eject` keeps the total;
- `upgradeStep_inv`, `supervisorStep_inv`: the total is unchanged;
- `newStep_inv`: the total does not increase. It falls only in the unreachable case `findings.md` F7.

The `*_keeps` theorems (and `host_eject_spec`) return `BalanceBound` of the result. The conservation
theorem after Ψ_A will compose them.

**`SelfInv`** ($x_s$ is an account; `Bridge.Acc.SelfInv`) is a type invariant of the context. Ψ_A
establishes it: `psiARun` runs the code only when $s$ is an account. Every host function preserves
it. Only `eject` assumes it. jam-lean's fallback account for an absent $x_s$ has an empty code hash,
which a 32-octet array cannot represent. With `SelfInv`, `eject` never reaches that fallback.

**Capacity.** No capacity hypothesis is needed. A strictly ascending map or set keyed by `u32` has
at most $2^{32}$ entries (`sortedMap_u32_length`, `sortedSet_u32_length`), which is below
`usize::MAX` under `h64`.

**`new`** reproduces jam-lean step by step:
- the account is built with `request_set`, so `host_new_spec` takes `HashRefines` (witness `host_new_model`);
- the payer's test is in `u128`;
- `check_id` runs `|d| + 1` steps, as jam-lean's fuel does;
- the new account is inserted before the payer's debited account, as jam-lean does (F7).

**Not proved here:**
- `transfer`, `query`, `solicit`, `forget` and `provide`;
- the combined handler and Ψ_A, which will establish `SelfInv` and discharge `BalanceBound`.

**Difftest** (`acc_acct`, 250 cases in CI): `new`, `upgrade`, `supervisor` and `eject` run on up to
four accounts. The accumulating service is often the others' supervisor, some accounts have no
items, and the payer, the registrar's chosen id and the next free id vary. Each case compares the
exit reason, gas, registers, every account's fields, the next free id and the modified services.

## `transfer`, `query`, `solicit`, `forget`, `provide` (PR6)

| Rust (`crates/jam-accumulate/src/host/accumulate.rs`) | jam-lean | Theorem |
|---|---|---|
| `host_transfer` | `AccHost.transfer` ($\Omega_T$) | `host_transfer_spec` (witness `host_transfer_model`); `host_transfer_keeps` (`Transfer.lean`) |
| `host_query` | `AccHost.query` ($\Omega_Q$) | `host_query_spec` (witness `host_query_model`); `host_query_keeps` (`Requests.lean`) |
| `host_solicit` | `AccHost.solicit` ($\Omega_S$) | `host_solicit_spec` (witness `host_solicit_model`); `host_solicit_keeps` (`Requests.lean`) |
| `host_forget` | `AccHost.forget` ($\Omega_F$) | `host_forget_spec` (witness `host_forget_model`); `host_forget_keeps` (`Requests.lean`) |
| `host_provide` | `AccHost.provide` ($\Omega_{\text{♈}}$) | `host_provide_spec` (witness `host_provide_model`); `host_provide_keeps` (`Provide.lean`) |
| `transfer_check`, `transfer_cash`, `transfer_commit`, `debit`, `credit` | `transferCode`, its CASH test, $\mathbf{d}'$ | `transfer_check_spec`, `transfer_cash_spec`, `transfer_commit_spec`, `debit_spec`, `credit_spec` |
| `prov_lt`, `prov_find`, sorted insert | jam-lean's order on $\mathbb{N}_S \times \mathbb{B}$, `insert` | `prov_lt_spec`, `prov_find_spec`, `prov_insert` |

The Spec restatements are in `lean/Spec/JamAccumulate/Rest.lean`:
- `transfer_eq` and `transferCode_eq` give the checks in order, with CASH read on the source's balances (`debitOk`, `srcAfter`);
- `queryRegs`, `solicitStep`, `forgetStep`, `provideStep` and their `_eq` lemmas;
- `transferAccts_total`: a committed transfer keeps the total for $o = 0$, and lowers it by the amount (now in the deferred transfer) otherwise;
- `transfer_keeps`, and in `RestInv.lean` / `ProvideInv.lean` the other `_keeps` facts.

**Hypotheses:**
- **`transfer`** takes `hbal : BalanceBound`, and returns it. The credit is a saturating `u64` add, where jam-lean adds in `Nat`. Under `hbal` it never saturates: with $s \neq d$ the source covers the amount, so $d$'s balance plus the amount is at most the two weights together (`weight_two_le_total`). The two therefore agree exactly. The debit is checked (CASH) before it is made.
- **`query`** takes `hself : SelfInv c.x`. jam-lean reads $\varphi_7 = 2^{64} - 1$ as `x.self`, falling back to its default account. The Rust reads $\mathbf{d}[x_s]$, which is the same thing under `SelfInv`; this is the same fix as `eject`.
- **`solicit`** takes `hcap : XCap c.x`. A new request inserts a storage key, and `SortedMap::insert` needs the dictionary below `usize::MAX`. This is the physical-capacity hypothesis `write` already has. `forget` needs none: it only writes keys that are present (`request_set_present_spec`).
- **`transfer`** takes `hxf` (the deferred-transfer vector below `usize::MAX`), and **`provide`** takes `hpv` (the provisions likewise). These will be discharged by a gas-indexed handler invariant in Ψ_A. Each push costs at least 575 or 3980 gas, and Ψ_A starts with empty vectors.
- `HashRefines` is needed by query, solicit, forget and provide. `henv` names the environment's slot, memo size and expunge period.

**Not proved here:** the combined handler and Ψ_A, which will establish `SelfInv` and discharge `hxf`/`hpv`, nor the conservation theorem that discharges `BalanceBound`.

**Difftest** (`acc_rest`, 250 cases in CI and 1250 at full scale) covers the following on two to four accounts:
- **Setup.** Accounts carry request histories of every length, sometimes with the preimage. The call often targets an account holding the request for the hash or blob in memory.
- **Transfers.** Immediate transfers ($o = 0$, including $s = d$) and deferred ones with an 8-octet memo, in modes 0–4. Outcomes reached: WHO, HUH ($p_s$, $p_d$), LOW, CASH, OK, panic and out of gas.
- **Requests.** Query reads histories of length 0–3. Solicit runs new requests and re-solicits of $[p, q]$, with HUH and FULL. Forget runs every history shape around $t - \mathsf{D}$, including the preimage drop.
- **Provide.** OK into existing provisions (order kept), HUH (already provided, or request not $[]$) and WHO.

Each case compares the exit reason, gas, registers, and for every account its balance, supervisor balance, items, octets, entry count and preimage count. It also compares the modified services, the deferred transfers and the provisions.

## The host-call handler $F$ (`AccHandler`)

| Rust (`crates/jam-accumulate/src/handler.rs`) | jam-lean | Theorem |
|---|---|---|
| `AccEnv` | `AccEnv` | bridge `Bridge.Acc.envOf` (field by field, `envOf_injective`); `EnvInv` |
| `dispatch` | `AccHost.dispatch` | `Refines.JamAccumulate.dispatch_spec` (every host-call id, under `DPre`) |
| `impl Host<M> for AccHandler<Hs>` | `accHostFn env` | `acc_handler_refines` (`HostRefinesWithInv … (HInv env) (accHandlerFn env)`), `acc_handler_step`, `accHandlerFn_gasNonIncreasing`, witness `acc_handler_model` |

`dispatch` mirrors `AccHost.dispatch` case by case; lookup, read and info read $x_s$ as
$\mathbf{d}[x_s]$, present by `SelfInv`. `accHandlerFn env` is jam-lean's `accHostFn env` on Rust handler
states: its next state is the unique one with the same environment whose context bridges to jam-lean's
(unique by `ctxOf_injective` under `CtxInv`; chosen with `Classical.choose`). Its existence is shown by
running the Rust handler on `ghostMem`, a memory instance on jam-lean's own memory with relation `=`,
used only as that witness.

**`HInv env h g`** (downward-closed in `g`): the environment is `env` with `EnvInv`; `CtxInv`, `SelfInv`,
`BalanceBound` of x and y; `575·|xfers| + 3980·|provisions| + g ≤ 2^64 − 1`; and every account of x has
`|entries| + g/2193 < usize::MAX`. Each call keeps it (`Spec.Acc.dispatch_keeps`, `dispatch_y`,
`dispatch_lists`, `dispatch_entries`), and it gives the host functions' preconditions (`dpre_of_hinv`:
`hxf`, `hpv`, `XCap`).

**Not proved here:** that Ψ_A establishes `HInv` at its start (the core child's `psi_a`, from the
block-level XCap row, `BalanceBound` and empty transfer and provision lists).

### Ψ_A's gas (jam-lean side, `lean/Spec/JamAccumulate/PsiAGas.lean`)

Facts about jam-lean's `psiA`, with no hypotheses, used for the accumulation statistics' bound and the
block-import assembly's `RoundOK` (5):

- `Spec.Acc.psiA_gasUsed_le`: Ψ_A run with gas $g$ uses at most $g$.
- `Spec.Acc.psiA_xferW_le`: $\sum_{t} (\mathsf{M}_T + t_g) \le u$ over Ψ_A's deferred transfers, with $u$ the gas
  used (`xferW`). `transfer` charges $\mathsf{M}_T + l$ exactly when it appends a transfer with gas $l$
  (`Spec.Acc.dispatch_xferW`, a third conjunct of `Frame`), and a checkpoint copies the regular dimension
  (`dispatch_y`), so both dimensions keep $\text{xferW} + \varrho \le \varrho_0$.
- The lift through Ψ_M is `Spec.Acc.psiM_gas_inv`: a context invariant indexed by the remaining gas,
  monotone in it and kept by every host call, holds of Ψ_M's final context at some $g'$ with $u = \varrho_0 - g'$.
- `Spec.Acc.psiA_provisions_le`: $|\mathbf{p}| \le u$ for Ψ_A's provisions $\mathbf{p}$, from
  `Spec.Acc.psiA_provisions_gas`: $\mathsf{M}_\Aries |\mathbf{p}| \le u$ ($\mathsf{M}_\Aries = 3980$). `provide` charges at
  least 3980 before it adds a provision, so `dispatch_lists` keeps $575|\mathbf{t}| + 3980|\mathbf{p}| + \varrho \le \varrho_0$
  in both dimensions (`ListInv`).

## The accumulation STF's types (early, ahead of the STF)

| Rust (`crates/jam-accumulate/src/accumulation.rs`) | jam-lean (`JAM/Accumulation.lean`) | Bridge (`lean/Bridge/JamAccumulation.lean`) |
| `ReadyEntry { report, deps }` | `ReadyEntry := WorkReport × OctetSet` | `readyEntryOf` (jam-codec's `workReport`, `hashSet`); `readyEntryOf_injective` under `ReadyInv` |
| `AccState { slot, entropy, ready, accumulated, pstate }` | `AccState` | `accStateOf` (`partialStateOf` for the partial state); `accStateOf_injective` under `AccStateInv` |
| `AccStat { digests, transfers, gas }` | `AccStat := Nat × Nat × Nat` | `accStatOf`; `accStatOf_injective` |
| `AccResult { state, stats, outputs }` (outputs are $\theta'$) | `AccResult` | `accResultOf`, `statEntryOf`, `outputOf`; `accResultOf_injective` under `AccStateInv` of the state |
| `AccumulationError` | `AccumulationError` | `accErrorOf`; `accErrorOf_injective` |

These types are here so block import can build its state before the STF lands. Every bridge is
field by field. The ready entries' dependency sets and the accumulated history are jam-codec
`HashSet`s, read through `hashSet` (ofList) under the ascending invariant that
`HashSet::from_sorted` establishes. `ReadyInv` and `AccStateInv` are not discharged yet: the
accumulation STF will return them for its result. When it lands, its theorem will also prove that
the `u32` counts and `u64` gas in the statistics do not wrap. The bridges stay `.val`.

## Conservation of value (jam-lean side)

`lean/Spec/JamAccumulate/Conservation/`: no Rust; theorems about jam-lean's `accumulate`.

| Theorem | Says |
|---|---|
| `accumulate_total_le` | the post-state's total balance is at most the pre-state's |
| `accFits_of_total` | `BalanceBound` of the pre-state gives `AccFits` (every round's supply is below 2^64) |
| `accPar_supply_le` | one round (Δ*) never raises total balance plus pending transfers |
| `accPar_supply_le_of` | the merge (`discardIfBoth`, M(s), `collectNew`, `integrateProvisions`) creates no value, given each run's `RunOut` |
| `accOne_runOut` | each Δ₁ run meets `RunOut`: only accounts the service owns are modified, and value plus new transfers is at most the input value plus the credit received |
| `stepOK` | every host call keeps the per-run invariant `RunInv2` at contexts with room |
| `checkId_free`, `checkId_free_ne`, `checkId_range` | jam-lean's id search returns a free id in range when the dictionary has room |
| `dispatch_changed_modified`, `dispatch_debit_modified` | every host call marks each account it changes (unless new), and so each account it debits, as modified; the merge's `discardIfBoth` relies on this. Hypothesis `hfresh`: $x$'s next free id is not an account, which `RunInv2.fresh` gives under `IdRoom` (the same F8 case) |

**Per-run invariant `RunInv2`.** Its fields:
- `X` is service `j`'s and `j` is an account;
- modified accounts of the input state are ones `j` owns (`j` or `E(j)`);
- `j` gains no rights over old accounts (`sup`), and old accounts that disappeared were ejected by `j` (`gone`), which covers eject-then-new id reuse;
- the next free id is in range and, with room, free;
- a value bound for every key set `P` covering the modified accounts.

It is kept through Ψ_M by `psiM_ctx_inv_calls` (`Trace.lean`), which only needs the invariant preserved at contexts where the run actually calls its host function.

**Hypothesis: `BlockRoom` (findings F8).** It excludes the case GP leaves undefined (id range full; check() does not terminate); upstream note jam-lean v0.8.1-A77. jam-lean's `checkId` bounds its search by fuel and can then return a taken id, which breaks conservation (F8's counterexample).
- `RunRoom` asks for `IdRoom` ($|\mathbf{d}| + 43 \le N$; `new`'s next-id search starts 42 past the id it inserts) at every context in the run's actual host-call trace (`callsOKM`).
- `BlockRoom` asks for it in every run of every round.
- It is isolated, so if a jam-lean behaviour is chosen for the full range later, only this hypothesis changes.

**Not proved here:** anything about the Rust (the Rust accumulation's refinement is in the Ψ_A / outer PRs); the deposit-threshold bounds (a separate route).

