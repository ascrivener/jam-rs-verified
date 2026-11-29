import DiffTest.JamPvmExecMem
import DiffTest.JamAccount
import DiffTest.JamWork
import Generated.JamAccumulate.Funs

/-! Differential cases for `crates/jam-accumulate/src/host/general.rs` (written by
`crates/jam-difftest/src/accumulate.rs`): the generated general host functions on the page memory
(`memory.Memory` and its `Mem` instance), a register file and their context. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamAccumulate

open DiffTest jam_accumulate DiffTest.JamPvmMemory

/-- The case tags this module checks. -/
def tags : List String := ["acc_host", "acc_bounds", "acc_count"]

def statusStr : jam_pvm.psi_h.HostStatus → String
  | .Cont => "cont"
  | .Panic => "panic"
  | .Oog => "oog"

/-- An account replayed from `acct_ops`-style operations (`-` for none) from the empty account. -/
def accountOf (ops : String) : Option jam_account.ServiceAccount := do
  let os := if ops == "-" then [] else ops.splitOn ","
  let (_, a) ← JamAccount.opsRun os JamAccount.emptyAccount
  pure a

/-- The other accounts, `;`-separated `<id>=<ops>`, inserted in order. -/
def accountsOf (s : String) : Option (jam_collections.SortedMap U32 jam_account.ServiceAccount) := do
  let es := if s == "-" then [] else s.splitOn ";"
  es.foldlM (fun d e => do
    let [id, ops] := e.splitOn "=" | none
    let a ← accountOf ops
    JamAccount.okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d
      (← JamAccount.u32Of id) a))
    (alloc.vec.Vec.new _)

/-- One accumulation input: `t.<src>.<dst>.<sup>.<amount>.<memo>.<gas>` or
    `o.<p>.<e>.<a>.<y>.<gas>.<trace>.<result>`. -/
def inputOf (s : String) : Option jam_work.AccumulateInput :=
  match s.splitOn "." with
  | ["t", src, dst, u, amt, memo, gas] => do
    pure (.Transfer (jam_work.DeferredTransfer.mk (← JamWork.u32Of src) (← JamWork.u32Of dst) (u == "1")
      (← JamWork.u64Of amt) (← vecOf (← parseHex memo)) (← JamWork.u64Of gas)))
  | ["o", p, e, a, y, g, t, r] => do
    pure (.Operand (jam_work.OperandTuple.mk (← JamWork.hashOf p) (← JamWork.hashOf e)
      (← JamWork.hashOf a) (← JamWork.hashOf y) (← JamWork.u64Of g) (← vecOf (← parseHex t))
      (← JamWork.resultOf r)))
  | _ => none

def inputsOf (s : String) : Option (Slice jam_work.AccumulateInput) := do
  let xs ← if s == "-" then some [] else (s.splitOn "/").mapM inputOf
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["acc_host", f, pages, writes, regs, gas, x1, x2, x3, st, gas', regs', win, h] => do
    let m ← build pages writes
    let r ← JamPvmExecMem.regsOf regs
    let g ← u64of (← gas.toNat?)
    let inst := jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
    let ((s, g'), r', m') ← match f with
      | "gas" => do
        let ((s, g'), r') ← okv (host.general.host_gas g r)
        pure ((s, g'), r', m)
      | "fetch" => okv (host.general.host_fetch inst g r m (← JamWork.paramsOf (x1.splitOn ","))
          (← sliceOf (← parseHex x2)) (← inputsOf x3))
      | "lookup" => okv (host.general.host_lookup inst g r m (← accountOf x1) (← accountsOf x2))
      | "read" => okv (host.general.host_read JamAccount.blake2bInst inst g r m (← accountOf x1)
          (← accountsOf x2))
      | "info" => okv (host.general.host_info inst g r m (← accountOf x1) (← accountsOf x2))
      | _ => none
    let _ := x3
    let hx ← readN m' (← u32of (← win.toNat?)) 16#usize
    pure (statusStr s == st && toString g'.val == gas' && JamPvmExecMem.regsStr r' == regs' && hx == h)
  | ["acc_bounds", code, a, b] => do
    let (a', b') ← okv (host.general.heap_bounds (← sliceOf (← parseHex code)))
    pure (toString a'.val == a && toString b'.val == b)
  | ["acc_count", pages, lo, hi, c] => do
    let m ← build pages "-"
    let c' ← okv (host.general.count_writable jam_pvm.memory.Memory.Insts.Jam_pvmMemMem m
      (← u64of (← lo.toNat?)) (← u64of (← hi.toNat?)))
    pure (toString c'.val == c)
  | _ => none

end DiffTest.JamAccumulate
