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
def tags : List String := ["acc_host", "acc_bounds", "acc_count", "acc_ctx"]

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

/-- `acc_ctx`'s accounts: `;`-separated `<id>:<sup>:<supc>:<created>:<bal>:<sbal>:<gratis>=<ops>`. -/
def ctxAccountsOf (s : String) : Option (jam_collections.SortedMap U32 jam_account.ServiceAccount) := do
  let es := if s == "-" then [] else s.splitOn ";"
  es.foldlM (fun d e => do
    let [hd, ops] := e.splitOn "=" | none
    let [id, su, sc, cr, bal, sbal, gr] := hd.splitOn ":" | none
    let a ← accountOf ops
    let a := { a with supervisor := ← JamAccount.u32Of su, supervisor_created := ← JamAccount.u32Of sc,
                      created := ← JamAccount.u32Of cr, balance := ← JamAccount.u64Of bal,
                      supervisor_balance := ← JamAccount.u64Of sbal, gratis := ← JamAccount.u64Of gr }
    JamAccount.okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d
      (← JamAccount.u32Of id) a))
    (alloc.vec.Vec.new _)

def emptyImpl (id : U32) (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) : ctx.Implications :=
  { id := id,
    state := { accounts := d, staging := alloc.vec.Vec.new _, auth_queue := alloc.vec.Vec.new _,
               manager := 0#u32, assigners := alloc.vec.Vec.new _, delegator := 0#u32, registrar := 0#u32,
               always_acc := alloc.vec.Vec.new _ },
    next_free := 0#u32, xfers := alloc.vec.Vec.new _, yield_ := none, provisions := alloc.vec.Vec.new _,
    modified := alloc.vec.Vec.new _ }

def joinNat (xs : List Nat) : String := if xs.isEmpty then "-" else ",".intercalate (xs.map toString)

/-- The context summary (see `ctx_digest` in `crates/jam-difftest/src/accumulate.rs`). -/
def ctxDigest (c : ctx.AccCtx) : String :=
  let xm := joinNat ((c.x.modified : alloc.vec.Vec U32).val.map (fun (x : U32) => x.val))
  let y := match c.x.yield_ with
    | none => "-"
    | some (h : Std.Array U8 32#usize) => JamAccount.hexStr (h.val.map (fun (b : U8) => b.val))
  let xa : alloc.vec.Vec (jam_collections.Entry U32 jam_account.ServiceAccount) := c.x.state.accounts
  let accs := if xa.val.isEmpty then "-" else
    ",".intercalate (xa.val.map fun e =>
      s!"{e.key.val}.{e.value.items.val}.{e.value.octets.val}")
  let ya := joinNat ((c.y.state.accounts : alloc.vec.Vec (jam_collections.Entry U32 jam_account.ServiceAccount)).val.map (fun e => e.key.val))
  let ym := joinNat ((c.y.modified : alloc.vec.Vec U32).val.map (fun (x : U32) => x.val))
  s!"m={xm}|y={y}|a={accs}|Y={ya}|M={ym}"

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
  | ["acc_ctx", f, pages, writes, regs, gas, xid, accs, st, gas', regs', win, h, dg] => do
    let m ← build pages writes
    let r ← JamPvmExecMem.regsOf regs
    let g ← u64of (← gas.toNat?)
    let c : ctx.AccCtx := { x := emptyImpl (← JamAccount.u32Of xid) (← ctxAccountsOf accs),
                            y := emptyImpl 0#u32 (alloc.vec.Vec.new _) }
    let inst := jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
    let ((s, g'), r', m', c') ← match f with
      | "write" => okv (host.accumulate.host_write JamAccount.blake2bInst inst g r m c)
      | "checkpoint" => do
        let ((s, g'), r') ← okv (host.accumulate.host_checkpoint g r c)
        pure ((s, g'), r'.1, m, r'.2)
      | "yield" => okv (host.accumulate.host_yield inst g r m c)
      | _ => none
    let hx ← readN m' (← u32of (← win.toNat?)) 16#usize
    pure (statusStr s == st && toString g'.val == gas' && JamPvmExecMem.regsStr r' == regs' && hx == h &&
      ctxDigest c' == dg)
  | _ => none

end DiffTest.JamAccumulate
