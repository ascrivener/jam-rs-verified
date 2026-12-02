import DiffTest.Common
import Generated.JamStatistics.Funs

/-! Differential cases for `crates/jam-statistics` (written by
`crates/jam-difftest/src/statistics.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamStatistics

open DiffTest jam_statistics

/-- The case tags this module checks. -/
def tags : List String := ["stat_val", "stat_core", "stat_svc"]

def listOf (s : String) (sep : String) : List String := if s == "-" then [] else s.splitOn sep

def toVec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

def toSlice {α : Type} (l : List α) : Option (Slice α) :=
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

def uOf (bits : Nat) (s : String) : Option Nat := do
  let x ← s.toNat?
  if x < 2 ^ bits then some x else none

def u64Of (s : String) : Option U64 := do pure ⟨BitVec.ofNat 64 (← uOf 64 s)⟩
def u32Of (s : String) : Option U32 := do pure ⟨BitVec.ofNat 32 (← uOf 32 s)⟩
def u16Of (s : String) : Option U16 := do pure ⟨BitVec.ofNat 16 (← uOf 16 s)⟩

def hashOf (s : String) : Option (Std.Array U8 32#usize) := do
  let l := (← parseHex s).map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (32#usize).val then some (Std.Array.make 32#usize l h) else none

def zeroHash : Std.Array U8 32#usize :=
  Std.Array.make 32#usize (List.replicate 32 (0#u8)) (by simp)

def vrecOf (s : String) : Option ValidatorRecord := do
  let [a, b, c, d, e, f] := s.splitOn "." | none
  pure { blocks := ← u64Of a, tickets := ← u64Of b, preimages := ← u64Of c,
         preimages_size := ← u64Of d, guarantees := ← u64Of e, assurances := ← u64Of f }

def vrecStr (r : ValidatorRecord) : String :=
  s!"{r.blocks.val}.{r.tickets.val}.{r.preimages.val}.{r.preimages_size.val}.{r.guarantees.val}.{r.assurances.val}"

def crecStr (r : CoreRecord) : String :=
  s!"{r.da_load.val}.{r.popularity.val}.{r.imports.val}.{r.xt_count.val}.{r.xt_size.val}.{r.exports.val}.{r.bundle_len.val}.{r.gas_used.val}"

def joinOr (xs : List String) (sep : String) : String := if xs.isEmpty then "-" else sep.intercalate xs

def digestOf (s : String) : Option jam_codec.WorkDigest := do
  let [g, i, x, z, e] := s.splitOn "." | none
  pure { service := 0#u32, code_hash := zeroHash, payload_hash := zeroHash, gas_limit := 0#u64,
         result := .Ok (alloc.vec.Vec.new U8), gas_used := ← u64Of g, import_count := ← u64Of i,
         extrinsic_count := ← u64Of x, extrinsic_size := ← u64Of z, export_count := ← u64Of e }

def reportOf (s : String) : Option jam_codec.WorkReport := do
  let [c, b, n, ds] := s.splitOn ":" | none
  let ds ← (listOf ds ";").mapM digestOf
  pure { spec := { package_hash := zeroHash, bundle_length := ← u32Of b, erasure_root := zeroHash,
                   erasure_shards := 0#u16, segment_root := zeroHash, segment_count := ← u16Of n },
         context := { anchor_hash := zeroHash, anchor_slot := 0#u32, anchor_state_root := zeroHash,
                      anchor_acc_out_log := zeroHash, lookup_anchor_hash := zeroHash,
                      lookup_anchor_slot := 0#u32, lookup_anchor_state_root := zeroHash,
                      prerequisites := alloc.vec.Vec.new _ },
         core := ← u16Of c, authorizer_hash := zeroHash, auth_gas_used := 0#u64,
         auth_trace := alloc.vec.Vec.new U8, segment_root_lookup := alloc.vec.Vec.new _,
         digests := ← toVec ds }

def bitsOf (s : String) : Option (alloc.vec.Vec Bool) :=
  if s == "." then toVec [] else toVec (s.toList.map (· == '1'))

def preimageOf (s : String) : Option jam_codec.Preimage := do
  let n ← s.toNat?
  pure { requester := 0#u32, blob := ← toVec (List.replicate n (7#u8)) }

def sdigestOf (s : String) : Option jam_codec.WorkDigest := do
  let [sv, g, i, x, z, e] := s.splitOn "." | none
  let d ← digestOf s!"{g}.{i}.{x}.{z}.{e}"
  pure { d with service := ← u32Of sv }

def sreportOf (s : String) : Option jam_codec.WorkReport := do
  let ds ← if s == "." then some [] else (s.splitOn ";").mapM sdigestOf
  let r ← reportOf "0:0:0:-"
  pure { r with digests := ← toVec ds }

def spreimageOf (s : String) : Option jam_codec.Preimage := do
  let [r, n] := s.splitOn ":" | none
  pure { requester := ← u32Of r, blob := ← toVec (List.replicate (← n.toNat?) (7#u8)) }

def accOf (s : String) : Option jam_work.AccStat := do
  let [sv, n, t, g] := s.splitOn "." | none
  pure { service := ← u32Of sv, count := ← u32Of n, transfers := ← u64Of t, gas := ← u64Of g }

def srecStr (r : ServiceRecord) : String :=
  s!"{r.provided_count.val}.{r.provided_size.val}.{r.refinement_count.val}.{r.refinement_gas.val}.{r.imports.val}.{r.xt_count.val}.{r.xt_size.val}.{r.exports.val}.{r.acc_count.val}.{r.acc_transfers.val}.{r.acc_gas.val}"

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["stat_val", e, prior, slot, author, tickets, curr, last, assurers, lens, active, reps, out] => do
    let curr ← toSlice (← (listOf curr ",").mapM vrecOf)
    let last ← toSlice (← (listOf last ",").mapM vrecOf)
    let assurers ← toSlice (← (listOf assurers ",").mapM u16Of)
    let pre ← toSlice (← (listOf lens ",").mapM preimageOf)
    let active ← toSlice (← (listOf active ",").mapM hashOf)
    let reps ← toVec (← (listOf reps ",").mapM hashOf)
    let r := validator_stats (← u32Of e) curr last (← u32Of prior) (← u32Of slot) assurers
      (← u16Of author) (← u64Of tickets) pre active reps
    match r.match with
    | .ok none => pure (out == "-")
    | .ok (some (c, l)) =>
      pure (out == s!"{joinOr (c.val.map vrecStr) ","}/{joinOr (l.val.map vrecStr) ","}")
    | _ => pure false
  | ["stat_core", cores, inc, av, bf, out] => do
    let n ← cores.toNat?
    if Usize.max < n then none
    let inc ← toSlice (← (listOf inc ",").mapM reportOf)
    let av ← toSlice (← (listOf av ",").mapM reportOf)
    let bf ← toSlice (← (listOf bf ",").mapM bitsOf)
    let r := core_stats ⟨BitVec.ofNat _ n⟩ inc av bf
    match r.match with
    | .ok none => pure (out == "-")
    | .ok (some c) => pure (out == "+" ++ joinOr (c.val.map crecStr) ",")
    | _ => pure false
  | ["stat_svc", inc, pre, acc, out] => do
    let inc ← toSlice (← (listOf inc ",").mapM sreportOf)
    let pre ← toSlice (← (listOf pre ",").mapM spreimageOf)
    let acc ← toSlice (← (listOf acc ",").mapM accOf)
    match (service_stats inc pre acc).match with
    | .ok none => pure (out == "-")
    | .ok (some m) =>
      pure (out == "+" ++ joinOr (m.val.map fun e => s!"{e.key.val}={srecStr e.value}") ",")
    | _ => pure false
  | _ => none

end DiffTest.JamStatistics
