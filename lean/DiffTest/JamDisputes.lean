import DiffTest.Common
import Generated.JamDisputes.Funs

/-! Differential cases for `crates/jam-disputes` (written by `crates/jam-difftest/src/disputes.rs`).
Ed25519 is the same toy verifier on both sides (`toySig`); $\rho$ is all-empty, so the Blake2b
parameter is never called. Cryptography is a parameter of the theorems. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamDisputes

open DiffTest jam_disputes

/-- The case tags this module checks. -/
def tags : List String := ["disp"]

/-- The toy hash of `crates/jam-difftest/src/disputes.rs`, on octet values. -/
def toyNat (m : List Nat) : List Nat :=
  let h := (m.zipIdx).foldl (fun h (b, i) =>
    h.set (i % 32) ((h.getD (i % 32) 0 * 31 + b + i) % 256)) (List.replicate 32 0)
  h.set 0 ((h.getD 0 0) ^^^ (m.length % 256))

/-- The toy verifier: the signature's first 32 octets are the toy hash of key ⌢ message. -/
def toySig : jam_ed25519.EdVerify Unit where
  ed_verify k m s :=
    let sv := s.val.map (·.val)
    .ok (decide (32 ≤ sv.length) && sv.take 32 == toyNat (k.val.map (·.val) ++ m.val.map (·.val)))

/-- Never called ($\rho$ is all-empty). -/
def noHash : jam_hash.Blake2b256 Unit where
  hash256 _ := .fail .panic

def toArr {n : Usize} (l : List Nat) : Option (Std.Array U8 n) :=
  let l := l.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = n.val then some (Std.Array.make n l h) else none

def hashOf (s : String) : Option (Std.Array U8 32#usize) := do toArr (← parseHex s)
def sigOf (s : String) : Option (Std.Array U8 64#usize) := do toArr (← parseHex s)

def hexOf (l : List Nat) : String :=
  if l.isEmpty then "-" else String.join (l.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.mk [d (b / 16), d (b % 16)])

def toVec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

def toSlice {α : Type} (l : List α) : Option (Slice α) :=
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

def listOf {α : Type} (sep : String) (s : String) (f : String → Option α) : Option (List α) :=
  if s == "-" then some [] else (s.splitOn sep).mapM f

def hashesOf (s : String) : Option (List (Std.Array U8 32#usize)) := listOf "," s hashOf

def hashesStr (l : List (Std.Array U8 32#usize)) : String :=
  if l.isEmpty then "-" else ",".intercalate (l.map fun h => hexOf (h.val.map (·.val)))

def u32Of (s : String) : Option U32 := do
  let n ← s.toNat?
  if n < 2 ^ 32 then some ⟨BitVec.ofNat 32 n⟩ else none

def u16Of (s : String) : Option U16 := do
  let n ← s.toNat?
  if n < 2 ^ 16 then some ⟨BitVec.ofNat 16 n⟩ else none

def boolOf (s : String) : Option Bool :=
  if s == "1" then some true else if s == "0" then some false else none

def judgmentOf (s : String) : Option jam_codec.Judgment := do
  let [v, i, g] := s.splitOn "." | none
  pure { valid := ← boolOf v, index := ← u16Of i, signature := ← sigOf g }

def verdictOf (s : String) : Option jam_codec.Verdict := do
  let [t, a, vs] := s.splitOn "/" | none
  pure { target := ← hashOf t, age := ← u32Of a, votes := ← toVec (← listOf "+" vs judgmentOf) }

def culpritOf (s : String) : Option jam_codec.Culprit := do
  let [t, k, g] := s.splitOn "/" | none
  pure { target := ← hashOf t, key := ← hashOf k, signature := ← sigOf g }

def faultOf (s : String) : Option jam_codec.Fault := do
  let [t, v, k, g] := s.splitOn "/" | none
  pure { target := ← hashOf t, valid := ← boolOf v, key := ← hashOf k, signature := ← sigOf g }

def setOf (s : String) : Option (jam_collections.SortedSet (Std.Array U8 32#usize)) := do
  toVec (← hashesOf s)

def errIndex : DisputesError → Nat
  | .AlreadyJudged => 0 | .BadVoteSplit => 1 | .VerdictsNotSortedUnique => 2
  | .JudgementsNotSortedUnique => 3 | .CulpritsNotSortedUnique => 4 | .FaultsNotSortedUnique => 5
  | .NotEnoughFaults => 6 | .CulpritsVerdictNotBad => 7 | .FaultVerdictWrong => 8
  | .OffenderAlreadyReported => 9 | .BadJudgementAge => 10 | .BadValidatorIndex => 11
  | .BadSignature => 12 | .BadGuarantorKey => 13 | .BadAuditorKey => 14 | .BadVotesCount => 15
  | .TooManyVerdicts => 16 | .TooManyCulprits => 17 | .TooManyFaults => 18

def resultStr : core.result.Result DisputesOutput DisputesError → String
  | .Err e => s!"err:{errIndex e}"
  | .Ok o => s!"ok:{hashesStr o.state.good.val};{hashesStr o.state.bad.val};{hashesStr o.state.wonky.val};{hashesStr o.state.offenders.val};{hashesStr o.offenders_mark.val};{(o.assignments.val.filter (·.isNone)).length}"

def okv {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["disp", e, slot, act, prev, good, bad, wonky, off, rhoLen, vs, cs, fs, out] => do
    let psi : DisputesState :=
      { good := ← setOf good, bad := ← setOf bad, wonky := ← setOf wonky, offenders := ← setOf off }
    let x : jam_codec.Disputes :=
      { verdicts := ← toVec (← listOf "," vs verdictOf), culprits := ← toVec (← listOf "," cs culpritOf),
        faults := ← toVec (← listOf "," fs faultOf) }
    let rho ← toVec (List.replicate (← rhoLen.toNat?) (none : Option jam_codec.AvailAssignment))
    let r := disputes_transition noHash toySig (← u32Of e) (← u32Of slot) (← toSlice (← hashesOf act))
      (← toSlice (← hashesOf prev)) psi rho x
    pure ((okv r).map resultStr == some out)
  | _ => none

end DiffTest.JamDisputes
