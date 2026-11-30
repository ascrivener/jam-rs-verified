import DiffTest.JamBlocks
import DiffTest.JamShuffle
import DiffTest.JamWork
import DiffTest.JamAssurances
import Generated.JamReports.Funs

/-! Differential cases for `crates/jam-reports` (written by `crates/jam-difftest/src/reports.rs`).
Blake2b is jam-lean's; `EdVerify` is the stub of `DiffTest.JamAssurances`; `LookupAnchor` is the stub
of the Rust side (known unless the lookup-anchor slot is a multiple of 7). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamReports

open DiffTest DiffTest.JamCodec DiffTest.JamBlocks

/-- The case tags this module checks. -/
def tags : List String := ["guarantees"]

/-- The stub `LookupAnchor`. -/
def stubAnchor : jam_reports.LookupAnchor Unit where
  known _ x := .ok (x.lookup_anchor_slot.val % 7 != 0)

/-- A map from hashes to hashes from comma-separated `key:value` (`-` if empty). -/
def hashMapOf (s : String) : Option (jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize)) :=
  vecOfList s fun e => match e.splitOn ":" with
    | [k, v] => do pure { key := ← hashOf (← parseHex k), value := ← hashOf (← parseHex v) }
    | _ => none

/-- A recent block from `h/s/a/slot/entries`. -/
def recentOf (s : String) : Option jam_codec.RecentBlock :=
  match s.splitOn "/" with
  | [h, sr, a, t, es] => do
    let b : jam_codec.RecentBlock := {
      header_hash := ← hashOf (← parseHex h), state_root := ← hashOf (← parseHex sr),
      acc_root := ← hashOf (← parseHex a), slot := ← u32Of t, reported := ← hashMapOf es }
    pure b
  | _ => none

/-- A service account from `id:code_hash:min_acc_gas`, its other fields empty or zero. -/
def serviceOf (s : String) : Option (jam_collections.Entry U32 jam_account.ServiceAccount) :=
  match s.splitOn ":" with
  | [id, c, g] => do
    let a : jam_account.ServiceAccount := {
      entries := alloc.vec.Vec.new _, preimages := alloc.vec.Vec.new _, items := 0#u32, octets := 0#u64,
      gratis := 0#u64, code_hash := ← hashOf (← parseHex c), balance := 0#u64, supervisor := 0#u32,
      supervisor_created := 0#u32, supervisor_balance := 0#u64,
      min_acc_gas := ⟨BitVec.ofNat _ (← g.toNat?)⟩, min_memo_gas := 0#u64, created := 0#u32,
      last_acc := 0#u32, parent := 0#u32 }
    pure { key := ← u32Of id, value := a }
  | _ => none

def listOf {α : Type} (s : String) (sep : String) (f : String → Option α) : Option (alloc.vec.Vec α) := do
  let xs ← if s == "." then some [] else (s.splitOn sep).mapM f
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

def hashesText (xs : List (Std.Array U8 32#usize)) : String :=
  if xs.isEmpty then "-" else ",".intercalate (xs.map fun h => hexOf (h.val.map (·.val)))

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["guarantees", pf, slot, active, previous, e2, e3, offenders, recent, pools, known, delta, rho, xs,
      out] => do
    let params ← DiffTest.JamWork.paramsOf (pf.splitOn ",")
    let i : jam_reports.ReportsInput := {
      slot := ← u32Of slot, active_ed := ← hashVecOf active, previous_ed := ← hashVecOf previous,
      entropy2 := ← hashOf (← parseHex e2), entropy3 := ← hashOf (← parseHex e3),
      offenders := ← hashVecOf offenders, recent := ← listOf recent "~" recentOf,
      auth_pools := ← listOf pools "~" hashVecOf, known := ← hashVecOf known }
    let r := jam_reports.guarantees DiffTest.JamShuffle.blake2bInst DiffTest.JamAssurances.stubEd
      stubAnchor params () i (← vecOfList delta serviceOf) (← rhoOf rho) (← listOf xs "~" guaranteeOf)
    match r.match with
    | .ok (.Err e) => pure (out == s!"err:{e.ctorIdx}")
    | .ok (.Ok o) => do
      let pairs := if o.reported.val.isEmpty then "-" else ",".intercalate (o.reported.val.map fun e =>
        hexOf (e.key.val.map (·.val)) ++ ":" ++ hexOf (e.value.val.map (·.val)))
      pure (out == s!"ok:{← rhoEncoding o.assignments.val};{hashesText o.reporters.val};{pairs}")
    | _ => pure false
  | _ => none

end DiffTest.JamReports
