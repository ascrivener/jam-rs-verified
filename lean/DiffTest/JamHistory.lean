import DiffTest.Common
import Generated.JamHistory.Funs

/-! Differential cases for `crates/jam-history` (written by `crates/jam-difftest/src/history.rs`). The
Keccak parameter is the same toy hash on both sides (`toy`); Keccak itself is a parameter of the
theorems. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamHistory

open DiffTest jam_history

/-- The case tags this module checks. -/
def tags : List String := ["hist_append", "hist_super", "hist_root", "hist_acc", "hist_mmr_enc"]

/-- The toy hash of `crates/jam-difftest/src/history.rs`, on octet values. -/
def toyNat (m : List Nat) : List Nat :=
  let h := (m.zipIdx).foldl (fun h (b, i) =>
    h.set (i % 32) ((h.getD (i % 32) 0 * 31 + b + i) % 256)) (List.replicate 32 0)
  h.set 0 ((h.getD 0 0) ^^^ (m.length % 256))

def toArr (l : List Nat) : Option (Std.Array U8 32#usize) :=
  let l := l.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (32#usize).val then some (Std.Array.make 32#usize l h) else none

/-- The toy hash as a `Keccak256` instance. -/
def toy : jam_hash.Keccak256 Unit where
  keccak256 m := match toArr (toyNat (m.val.map (·.val))) with
    | some a => .ok a
    | none => .fail .panic

def hashOf (s : String) : Option (Std.Array U8 32#usize) := do toArr (← parseHex s)

def hexOf (l : List Nat) : String :=
  String.join (l.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b / 16), d (b % 16)])

def toVec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

def toSlice {α : Type} (l : List α) : Option (Slice α) :=
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

def beltOf (s : String) : Option (List (Option (Std.Array U8 32#usize))) :=
  if s == "-" then some [] else (s.splitOn ",").mapM fun p =>
    if p == "_" then some none else some <$> hashOf p

def beltStr (b : List (Option (Std.Array U8 32#usize))) : String :=
  if b.isEmpty then "-" else ",".intercalate (b.map fun p =>
    match p with
    | none => "_"
    | some h => hexOf (h.val.map (·.val)))

def arrStr (a : Std.Array U8 32#usize) : String := hexOf (a.val.map (·.val))

def okv {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

def itemOf (x : String) : Option (alloc.vec.Vec U8) :=
  if x == "." then toVec [] else (parseHex x).bind fun bs => toVec (bs.map fun b => (⟨BitVec.ofNat 8 b⟩ : U8))

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["hist_append", b, l, out] => do
    let r := mmr_append toy (← toVec (← beltOf b)) (← hashOf l)
    pure ((okv r).map (fun v => beltStr v.val) == some out)
  | ["hist_super", b, out] => do
    let r := super_peak toy (← toSlice (← beltOf b))
    pure ((okv r).map arrStr == some out)
  | ["hist_root", items, out] => do
    let xs ← if items == "-" then some [] else (items.splitOn ",").mapM itemOf
    let r := merkle_root toy (← toSlice xs)
    pure ((okv r).map arrStr == some out)
  | ["hist_acc", theta, out] => do
    let os ← if theta == "-" then some [] else (theta.splitOn ",").mapM fun o => do
      let [s, h] := o.splitOn ":" | none
      let s ← s.toNat?
      if 2 ^ 32 ≤ s then none
      pure ({ service := ⟨BitVec.ofNat 32 s⟩, hash := ← hashOf h } : AccOutput)
    let r := acc_out_root toy (← toSlice os)
    pure ((okv r).map arrStr == some out)
  | ["hist_mmr_enc", b, out] => do
    let r := encode_mmr (← toSlice (← beltOf b)) (← toVec [⟨BitVec.ofNat 8 7⟩])
    let bs ← parseHex out
    pure ((okv r).map (fun v => v.val.map (·.val)) == some bs)
  | _ => none

end DiffTest.JamHistory
