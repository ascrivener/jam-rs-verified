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
| `heap_bounds`, `count_writable`, `host_grow_heap` | `heapBounds`, `hostGrowHeap` ($\Omega_{\text{♊}}$) | `heap_bounds_spec`, `count_writable_loop_spec`, `host_grow_heap_loop_spec`, `host_grow_heap_spec` |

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

**Known hot spot (parent decision).** `count_writable` makes one `Mem::writable` query per page of
$[a, b)$, which is up to $2^{20}$ queries per `grow_heap` call, to compute jam-lean's
$h = a + \lvert\{p \in [a, b) : \mu \text{ page } p = W\}\rvert$. It is to be replaced later by a
proved `count_writable_pages` on the memory's own page map. The same loop makes the whole
`host_grow_heap` too deep for the Lean interpreter's stack. So the difftest checks its parts
(`acc_bounds` for `heap_bounds`, `acc_count` for `count_writable` on a window), while
`host_grow_heap_spec` covers the whole call.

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
