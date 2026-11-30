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
def tags : List String := ["acc_host", "acc_bounds", "acc_count", "acc_ctx", "acc_priv", "acc_acct", "acc_rest"]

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

def vecOf {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

/-- `acc_priv`'s blobs: `;`-separated `<addr>@<hex>`, written octet by octet. -/
def writeBlobs (m : jam_pvm.memory.Memory) (s : String) : Option jam_pvm.memory.Memory := do
  let bs := if s == "-" then [] else s.splitOn ";"
  bs.foldlM (fun m b => do
    let [ai, hx] := b.splitOn "@" | none
    let a ← ai.toNat?
    let os ← parseHex hx
    (os.zipIdx).foldlM (fun m (o, j) => do
      okv (jam_pvm.memory.Memory.write m (← u32of ((a + j) % 2 ^ 32)) ⟨BitVec.ofNat 8 o⟩)) m) m

/-- `<manager>:<delegator>:<registrar>:<assigners>:<always>`. -/
def privOf (s : String) : Option (U32 × U32 × U32 × List U32 × jam_collections.SortedMap U32 U64) := do
  let [mg, dl, rg, asg, al] := s.splitOn ":" | none
  let asg' ← (items asg).mapM JamAccount.u32Of
  let z ← (items al).foldlM (fun d e => do
    let [k, v] := e.splitOn "." | none
    JamAccount.okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d
      (← JamAccount.u32Of k) (← JamAccount.u64Of v)))
    (alloc.vec.Vec.new _)
  pure (← JamAccount.u32Of mg, ← JamAccount.u32Of dl, ← JamAccount.u32Of rg, asg', z)

def privStr (s : ctx.PartialState) : String :=
  let z : alloc.vec.Vec (jam_collections.Entry U32 U64) := s.always_acc
  let zs := if z.val.isEmpty then "-" else ",".intercalate (z.val.map fun e => s!"{e.key.val}.{e.value.val}")
  s!"{s.manager.val}:{s.delegator.val}:{s.registrar.val}:{joinNat ((s.assigners : alloc.vec.Vec U32).val.map (·.val))}:{zs}"

def zeroHash : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

/-- `acc_rest`'s accounts: `;`-separated `<id>:<sup>:<supc>:<created>:<bal>:<sbal>:<gratis>:<memogas>=<ops>`. -/
def restAccountsOf (s : String) : Option (jam_collections.SortedMap U32 jam_account.ServiceAccount) := do
  let es := if s == "-" then [] else s.splitOn ";"
  es.foldlM (fun d e => do
    let [hd, ops] := e.splitOn "=" | none
    let [id, su, sc, cr, bal, sbal, gr, mm] := hd.splitOn ":" | none
    let a ← accountOf ops
    let a := { a with supervisor := ← JamAccount.u32Of su, supervisor_created := ← JamAccount.u32Of sc,
                      created := ← JamAccount.u32Of cr, balance := ← JamAccount.u64Of bal,
                      supervisor_balance := ← JamAccount.u64Of sbal, gratis := ← JamAccount.u64Of gr,
                      min_memo_gas := ← JamAccount.u64Of mm }
    JamAccount.okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d
      (← JamAccount.u32Of id) a))
    (alloc.vec.Vec.new _)

/-- Provisions `<service>.<blob>`, comma-separated, in the given (ascending) order. -/
def provsOf (s : String) : Option (alloc.vec.Vec ctx.Provision) := do
  let ps ← (if s == "-" then [] else s.splitOn ",").mapM fun p => do
    let [sv, b] := p.splitOn "." | none
    pure ({ service := ← JamAccount.u32Of sv, blob := ← DiffTest.vecOf (← parseHex b) } : ctx.Provision)
  vecOf ps

def bytesHex (v : alloc.vec.Vec U8) : String := JamAccount.hexStr (v.val.map (·.val))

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
  | ["acc_priv", f, pages, blobs, regs, gas, cs, qs, xid, pv, st, gas', regs', dg] => do
    let m ← writeBlobs (← build pages "-") blobs
    let r ← JamPvmExecMem.regsOf regs
    let g ← u64of (← gas.toNat?)
    let p ← JamWork.paramsOf (((List.replicate 29 "0").set 3 cs).set 17 qs)
    let C ← cs.toNat?
    let Q ← qs.toNat?
    let (mg, dl, rg, asg, z) ← privOf pv
    let queue ← vecOf ((List.replicate C (← vecOf (List.replicate Q zeroHash))))
    let x0 := emptyImpl (← JamAccount.u32Of xid) (alloc.vec.Vec.new _)
    let av ← vecOf asg
    let s0 := x0.state
    let ps : ctx.PartialState := { s0 with auth_queue := queue, manager := mg, assigners := av, delegator := dl, registrar := rg, always_acc := z }
    let x : ctx.Implications := { x0 with state := ps }
    let c : ctx.AccCtx := { x := x, y := { x with id := 0#u32 } }
    let inst := jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
    let ((s, g'), r', _, c') ← match f with
      | "bless" => okv (host.accumulate.host_bless inst g r m p c)
      | "assign" => okv (host.accumulate.host_assign inst g r m p c)
      | "designate" => okv (host.accumulate.host_designate inst g r m p c)
      | _ => none
    let sx := c'.x.state
    let stg := (sx.staging : alloc.vec.Vec (Std.Array U8 336#usize)).val.flatMap (fun k => k.val.map (·.val))
    let q := (sx.auth_queue : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 32#usize))).val.flatMap
      (fun hs => hs.val.flatMap (fun h => h.val.map (·.val)))
    pure (statusStr s == st && toString g'.val == gas' && JamPvmExecMem.regsStr r' == regs' &&
      s!"{privStr sx}|{JamAccount.hexStr stg}|{JamAccount.hexStr q}" == dg)
  | ["acc_acct", f, pages, blobs, regs, gas, slot, xid, mrn, accs, st, gas', regs', dg] => do
    let m ← writeBlobs (← build pages "-") blobs
    let r ← JamPvmExecMem.regsOf regs
    let g ← u64of (← gas.toNat?)
    let sl ← JamAccount.u32Of slot
    let [mg, rg, nx] := mrn.splitOn ":" | none
    let x0 := emptyImpl (← JamAccount.u32Of xid) (← ctxAccountsOf accs)
    let s0 := x0.state
    let ps : ctx.PartialState := { s0 with manager := ← JamAccount.u32Of mg, registrar := ← JamAccount.u32Of rg }
    let x : ctx.Implications := { x0 with state := ps, next_free := ← JamAccount.u32Of nx }
    let c : ctx.AccCtx := { x := x, y := { x with id := 0#u32 } }
    let inst := jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
    let ((s, g'), r', c') ← match f with
      | "new" => do
        let ((s, g'), r', _, c') ← okv (host.accumulate.host_new JamAccount.blake2bInst inst g r m sl c)
        pure ((s, g'), r', c')
      | "upgrade" => do
        let ((s, g'), r', _, c') ← okv (host.accumulate.host_upgrade inst g r m c)
        pure ((s, g'), r', c')
      | "supervisor" => okv (host.accumulate.host_supervisor g r c)
      | "eject" => okv (host.accumulate.host_eject g r sl c)
      | _ => none
    let xa : alloc.vec.Vec (jam_collections.Entry U32 jam_account.ServiceAccount) := c'.x.state.accounts
    let accStrs := xa.val.map fun e =>
      let a := e.value
      s!"{e.key.val}.{a.balance.val}.{a.supervisor_balance.val}.{a.supervisor.val}.{a.supervisor_created.val}.{a.created.val}.{a.items.val}.{a.octets.val}.{a.gratis.val}.{a.min_acc_gas.val}.{a.min_memo_gas.val}.{a.parent.val}.{JamAccount.hexStr (a.code_hash.val.map (·.val))}"
    let accs' := if accStrs.isEmpty then "-" else ",".intercalate accStrs
    let mods := joinNat ((c'.x.modified : alloc.vec.Vec U32).val.map (·.val))
    pure (statusStr s == st && toString g'.val == gas' && JamPvmExecMem.regsStr r' == regs' &&
      s!"{accs'}|{c'.x.next_free.val}|{mods}" == dg)
  | ["acc_rest", f, pages, blobs, regs, gas, slot, xid, accs, provs, st, gas', regs', dg] => do
    let m ← writeBlobs (← build pages "-") blobs
    let r ← JamPvmExecMem.regsOf regs
    let g ← u64of (← gas.toNat?)
    let sl ← JamAccount.u32Of slot
    let p ← JamWork.paramsOf (((List.replicate 29 "0").set 4 "32").set 26 "8")
    let x0 := emptyImpl (← JamAccount.u32Of xid) (← restAccountsOf accs)
    let x : ctx.Implications := { x0 with provisions := ← provsOf provs }
    let c : ctx.AccCtx := { x := x, y := { x with id := 0#u32 } }
    let inst := jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
    let ((s, g'), r', _, c') ← match f with
      | "transfer" => okv (host.accumulate.host_transfer inst g r m p c)
      | "query" => okv (host.accumulate.host_query JamAccount.blake2bInst inst g r m c)
      | "solicit" => okv (host.accumulate.host_solicit JamAccount.blake2bInst inst g r m sl c)
      | "forget" => okv (host.accumulate.host_forget JamAccount.blake2bInst inst g r m sl p c)
      | "provide" => okv (host.accumulate.host_provide JamAccount.blake2bInst inst g r m c)
      | _ => none
    let xa : alloc.vec.Vec (jam_collections.Entry U32 jam_account.ServiceAccount) := c'.x.state.accounts
    let accStrs := xa.val.map fun e =>
      let a := e.value
      let ne := (a.entries : alloc.vec.Vec _).val.length
      let np := (a.preimages : alloc.vec.Vec _).val.length
      s!"{e.key.val}.{a.balance.val}.{a.supervisor_balance.val}.{a.items.val}.{a.octets.val}.{ne}.{np}"
    let accs' := if accStrs.isEmpty then "-" else ",".intercalate accStrs
    let mods := joinNat ((c'.x.modified : alloc.vec.Vec U32).val.map (·.val))
    let xs : alloc.vec.Vec jam_work.DeferredTransfer := c'.x.xfers
    let xfStrs := xs.val.map fun t =>
      s!"{t.source.val}.{t.dest.val}.{if t.dest_supervisor then 1 else 0}.{t.amount.val}.{t.gas.val}.{bytesHex t.memo}"
    let xf := if xfStrs.isEmpty then "-" else ",".intercalate xfStrs
    let ps : alloc.vec.Vec ctx.Provision := c'.x.provisions
    let pvStrs := ps.val.map fun q => s!"{q.service.val}.{bytesHex q.blob}"
    let pv := if pvStrs.isEmpty then "-" else ",".intercalate pvStrs
    pure (statusStr s == st && toString g'.val == gas' && JamPvmExecMem.regsStr r' == regs' &&
      s!"{accs'}|{mods}|{xf}|{pv}" == dg)
  | _ => none

end DiffTest.JamAccumulate
