import DiffTest.JamAccumulate

/-! Differential cases for Δ* and Δ+ (`crates/jam-accumulate/src/delta.rs`, `seq.rs`), written by
`crates/jam-difftest/src/accseq.rs`: the generated `seq.acc_seq` on the interpreter (`invoke.Interp`),
the page memory and jam-lean's Blake2b, against the compiled Rust. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamAccSeq

open DiffTest jam_accumulate

/-- The case tags this module checks. -/
def tags : List String := ["acc_seq"]

/-- The chain parameters of every case (as `params` in `crates/jam-difftest/src/accseq.rs`). -/
def params : Option jam_work.Params :=
  JamWork.paramsOf ["0", "0", "0", "1", "32", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0",
    "0", "0", "0", "0", "0", "4000000", "0", "0", "8", "0", "0"]

/-- Accounts `<id>:<sup>:<supc>:<bal>:<sbal>:<memogas>:<code>`, `;`-separated; the code blob is a
    preimage and the code hash is its hash. -/
def accountsOf (s : String) : Option (jam_collections.SortedMap U32 jam_account.ServiceAccount) := do
  let es := if s == "-" then [] else s.splitOn ";"
  es.foldlM (fun d e => do
    let [id, su, sc, bal, sbal, mm, code] := e.splitOn ":" | none
    let a ← if code == "-" then pure JamAccount.emptyAccount else do
      let (_, a) ← JamAccount.opsRun ["p" ++ code] JamAccount.emptyAccount
      let h ← JamAccount.okv (JamAccount.blake2bInst.hash256 (← sliceOf (← parseHex code)))
      pure { a with code_hash := h }
    let a := { a with supervisor := ← JamAccount.u32Of su, supervisor_created := ← JamAccount.u32Of sc,
                      balance := ← JamAccount.u64Of bal, supervisor_balance := ← JamAccount.u64Of sbal,
                      min_memo_gas := ← JamAccount.u64Of mm }
    JamAccount.okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d
      (← JamAccount.u32Of id) a))
    (alloc.vec.Vec.new _)

/-- Deferred transfers `<src>.<dst>.<sup>.<amount>.<gas>` (empty memo), `/`-separated. -/
def xfersOf (s : String) : Option (Slice jam_work.DeferredTransfer) := do
  let xs ← (if s == "-" then [] else s.splitOn "/").mapM fun t => do
    let [src, dst, u, amt, gas] := t.splitOn "." | none
    pure (jam_work.DeferredTransfer.mk (← JamWork.u32Of src) (← JamWork.u32Of dst) (u == "1")
      (← JamWork.u64Of amt) (alloc.vec.Vec.new U8) (← JamWork.u64Of gas))
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

def zeroHash : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

/-- A digest `<service>.<gas_limit>.<o|e>`. -/
def digestOf (s : String) : Option jam_codec.WorkDigest := do
  let [sv, gl, r] := s.splitOn "." | none
  pure { service := ← JamWork.u32Of sv, code_hash := zeroHash, payload_hash := zeroHash,
         gas_limit := ← JamWork.u64Of gl,
         result := if r == "o" then .Ok (alloc.vec.Vec.new U8) else .Err .Panic,
         gas_used := 0#u64, import_count := 0#u64, extrinsic_count := 0#u64, extrinsic_size := 0#u64,
         export_count := 0#u64 }

/-- A report from its digests (`,`-separated); every other field zero or empty. -/
def reportOf (s : String) : Option jam_codec.WorkReport := do
  let ds ← (s.splitOn ",").mapM digestOf
  pure { spec := { package_hash := zeroHash, bundle_length := 0#u32, erasure_root := zeroHash,
                   erasure_shards := 0#u16, segment_root := zeroHash, segment_count := 0#u16 },
         context := { anchor_hash := zeroHash, anchor_slot := 0#u32, anchor_state_root := zeroHash,
                      anchor_acc_out_log := zeroHash, lookup_anchor_hash := zeroHash,
                      lookup_anchor_slot := 0#u32, lookup_anchor_state_root := zeroHash,
                      prerequisites := alloc.vec.Vec.new _ },
         core := 0#u16, authorizer_hash := zeroHash, auth_gas_used := 0#u64,
         auth_trace := alloc.vec.Vec.new U8, segment_root_lookup := alloc.vec.Vec.new _,
         digests := ← JamAccumulate.vecOf ds }

def reportsOf (s : String) : Option (Slice jam_codec.WorkReport) := do
  let rs ← (if s == "-" then [] else s.splitOn "/").mapM reportOf
  if h : rs.length ≤ Usize.max then some (Slice.from rs h) else none

def joinOr (xs : List String) (sep : String) : String := if xs.isEmpty then "-" else sep.intercalate xs

/-- The post-state summary (as `state_str` in `crates/jam-difftest/src/accseq.rs`). -/
def stateStr (e : ctx.PartialState) : String :=
  let xa : alloc.vec.Vec (jam_collections.Entry U32 jam_account.ServiceAccount) := e.accounts
  let accs := joinOr (xa.val.map fun en =>
    let a := en.value
    let ps : alloc.vec.Vec (jam_collections.Entry (Std.Array U8 32#usize) (alloc.vec.Vec U8)) := a.preimages
    s!"{en.key.val}.{a.balance.val}.{a.supervisor_balance.val}.{a.items.val}.{a.octets.val}.{a.created.val}.{a.last_acc.val}.{ps.val.length}") ","
  let z : alloc.vec.Vec (jam_collections.Entry U32 U64) := e.always_acc
  let al := joinOr (z.val.map fun en => s!"{en.key.val}.{en.value.val}") ","
  let asg := joinOr ((e.assigners : alloc.vec.Vec U32).val.map fun x => toString x.val) ","
  s!"{accs}|{e.manager.val}:{e.delegator.val}:{e.registrar.val}:{asg}:{al}"

def hashStr (h : Std.Array U8 32#usize) : String := JamAccount.hexStr (h.val.map (·.val))

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["acc_seq", fuel, g, slot, accs, pr, xs, rs, out] => do
    let p ← params
    let fuel ← fuel.toNat?
    let fuel : U128 ← if fuel < 2 ^ 128 then some ⟨BitVec.ofNat 128 fuel⟩ else none
    let g ← g.toInt?
    let g : I128 := ⟨BitVec.ofInt 128 g⟩
    let slot ← JamAccount.u32Of slot
    let d ← accountsOf accs
    let (mg, dl, rg, asg, al) ← JamAccumulate.privOf pr
    let e : ctx.PartialState :=
      { accounts := d, staging := alloc.vec.Vec.new _, auth_queue := alloc.vec.Vec.new _, manager := mg,
        assigners := ← JamAccumulate.vecOf asg, delegator := dl, registrar := rg, always_acc := al }
    let t ← xfersOf xs
    let r ← reportsOf rs
    let res ← JamAccount.okv (seq.acc_seq invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem JamAccount.blake2bInst () p zeroHash slot fuel g t r e al)
    let s := match res.1 with
      | .Ok (j, e2, b, u, td) =>
        let bs := joinOr ((b : alloc.vec.Vec (U32 × Std.Array U8 32#usize)).val.map fun (sv, h) =>
          s!"{sv.val}.{hashStr h}") ","
        let us := joinOr ((u : alloc.vec.Vec (U32 × U64)).val.map fun (sv, x) => s!"{sv.val}.{x.val}") ","
        let ts := joinOr ((td : alloc.vec.Vec jam_work.DeferredTransfer).val.map fun x =>
          s!"{x.source.val}.{x.dest.val}.{if x.dest_supervisor then 1 else 0}.{x.amount.val}.{x.gas.val}") ","
        s!"ok|{j.val}|{stateStr e2}|{bs}|{us}|{ts}"
      | .Err (.NewServiceConflict id) => s!"conflict.{id.val}"
      | .Err .FuelExhausted => "fuel"
    pure (s == out)
  | _ => none

end DiffTest.JamAccSeq
