import DiffTest.Common
import Generated.JamAuthorization.Funs

/-! Differential cases for `crates/jam-authorization` (written by
`crates/jam-difftest/src/authorization.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamAuthorization

open DiffTest jam_authorization

/-- The case tags this module checks. -/
def tags : List String := ["auth", "auth_keep"]

/-- A 32-octet hash from hex. -/
def hashOf (s : String) : Option (Std.Array U8 32#usize) := do
  let l := (← parseHex s).map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (32#usize).val then some (Std.Array.make 32#usize l h) else none

/-- A list of hashes: comma-separated hex, `.` for the empty list. -/
def hashListOf (s : String) : Option (List (Std.Array U8 32#usize)) :=
  if s == "." then some [] else (s.splitOn ",").mapM hashOf

/-- A list of lists of hashes: `;`-separated, `-` for none. -/
def listsOf (s : String) : Option (List (List (Std.Array U8 32#usize))) :=
  if s == "-" then some [] else (s.splitOn ";").mapM hashListOf

def toVec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

def toSlice {α : Type} (l : List α) : Option (Slice α) :=
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

def usizeOf (s : String) : Option Usize := do
  let x ← s.toNat?
  if x ≤ Usize.max then some ⟨BitVec.ofNat _ x⟩ else none

def usedOf (s : String) : Option (List UsedAuth) :=
  if s == "-" then some [] else (s.splitOn ",").mapM fun u => do
    let [c, h] := u.splitOn ":" | none
    let c ← c.toNat?
    if c < 2 ^ 16 then pure { core := ⟨BitVec.ofNat 16 c⟩, authorizer := ← hashOf h } else none

/-- The octets of each hash, for comparison. -/
def flat (l : List (Std.Array U8 32#usize)) : List (List Nat) := l.map fun a => a.val.map (·.val)

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["auth", cores, o, ps, qs, slot, used, out] => do
    let ps ← (← listsOf ps).mapM toVec
    let qs ← (← listsOf qs).mapM toVec
    let slot ← slot.toNat?
    if 2 ^ 32 ≤ slot then none
    let r := authorizations (← usizeOf cores) (← usizeOf o) (← toSlice ps) (← toSlice qs)
      ⟨BitVec.ofNat 32 slot⟩ (← toSlice (← usedOf used))
    let want := (← listsOf out).map flat
    match r.match with
    | .ok v => pure (v.val.map (fun p => flat p.val) == want)
    | _ => pure false
  | ["auth_keep", p, next, n, out] => do
    let p ← toSlice (← hashListOf p)
    let next ← if next == "-" then pure none else some <$> hashOf next
    let r := keep_last p next (← usizeOf n)
    let want := flat (← hashListOf out)
    match r.match with
    | .ok v => pure (flat v.val == want)
    | _ => pure false
  | _ => none

end DiffTest.JamAuthorization
