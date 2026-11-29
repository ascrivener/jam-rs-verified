import DiffTest.Common
import Generated.JamWork.Funs

/-! Differential cases for `crates/jam-work` (written by `crates/jam-difftest/src/work.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamWork

open DiffTest jam_work

/-- The case tags this module checks. -/
def tags : List String := ["work_params", "work_operand", "work_transfer"]

def okv {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

def u32Of (s : String) : Option U32 := do
  let x ← s.toNat?
  if x < 2 ^ 32 then some ⟨BitVec.ofNat 32 x⟩ else none

def u64Of (s : String) : Option U64 := do
  let x ← s.toNat?
  if x < 2 ^ 64 then some ⟨BitVec.ofNat 64 x⟩ else none

def hashOf (s : String) : Option (Array U8 32#usize) := do
  let l := (← parseHex s).map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (32#usize).val then some (Array.make 32#usize l h) else none

def resultOf (s : String) : Option jam_codec.WorkResult :=
  match s.front, (s.drop 1).toString with
  | 'o', h => do pure (.Ok (← vecOf (← parseHex h)))
  | 'e', "0" => some (.Err .OutOfGas)
  | 'e', "1" => some (.Err .Panic)
  | 'e', "2" => some (.Err .BadExports)
  | 'e', "3" => some (.Err .Oversize)
  | 'e', "4" => some (.Err .Bad)
  | 'e', "5" => some (.Err .Big)
  | _, _ => none

def paramsOf (fs : List String) : Option Params := do
  let [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28] := fs | none
  pure { item_deposit := ← u64Of a0, byte_deposit := ← u64Of a1, base_deposit := ← u64Of a2,
         core_count := ← u32Of a3, expunge_period := ← u32Of a4, epoch_len := ← u32Of a5,
         report_acc_gas := ← u64Of a6, package_auth_gas := ← u64Of a7, package_ref_gas := ← u64Of a8,
         block_acc_gas := ← u64Of a9, recent_history_len := ← u32Of a10,
         max_package_items := ← u32Of a11, max_report_deps := ← u32Of a12,
         max_block_tickets := ← u32Of a13, max_lookup_anchor_age := ← u32Of a14,
         auth_pool_size := ← u32Of a15, slot_seconds := ← u32Of a16, auth_queue_size := ← u32Of a17,
         rotation_period := ← u32Of a18, max_package_xts := ← u32Of a19,
         assurance_timeout := ← u32Of a20, max_auth_code_size := ← u32Of a21,
         max_input_size := ← u32Of a22, max_service_code_size := ← u32Of a23,
         max_package_imports := ← u32Of a24, max_report_var_size := ← u32Of a25,
         memo_size := ← u32Of a26, max_package_exports := ← u32Of a27,
         epoch_tail_start := ← u32Of a28 }

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["work_params", fs, out] => do
    let p ← paramsOf (fs.splitOn ",")
    let r ← okv (Params.encode p (alloc.vec.Vec.new U8))
    pure (r.val.map (·.val) == (← parseHex out))
  | ["work_operand", hp, he, ha, hy, g, t, r, out] => do
    let ph ← hashOf hp
    let sr ← hashOf he
    let au ← hashOf ha
    let py ← hashOf hy
    let gl ← u64Of g
    let tr ← vecOf (← parseHex t)
    let res ← resultOf r
    let o : OperandTuple := OperandTuple.mk ph sr au py gl tr res
    let enc ← okv (AccumulateInput.Insts.Jam_codecEncode.encode (.Operand o) (alloc.vec.Vec.new U8))
    pure (enc.val.map (·.val) == (← parseHex out))
  | ["work_transfer", s, d, u, amt, memo, gas, out] => do
    let src ← u32Of s
    let dst ← u32Of d
    let am ← u64Of amt
    let mm ← vecOf (← parseHex memo)
    let gs ← u64Of gas
    let x : DeferredTransfer := DeferredTransfer.mk src dst (u == "1") am mm gs
    let res ← okv (AccumulateInput.Insts.Jam_codecEncode.encode (.Transfer x) (alloc.vec.Vec.new U8))
    pure (res.val.map (·.val) == (← parseHex out))
  | _ => none

end DiffTest.JamWork
