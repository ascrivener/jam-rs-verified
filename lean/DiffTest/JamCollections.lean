import DiffTest.Common
import Generated.JamCollections.Funs

/-! Differential cases for `crates/jam-collections` (written by
`crates/jam-difftest/src/collections.rs`). Maps and sets are replayed from `empty` by the same
operation sequence, with every result and the final contents compared. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamCollections

open DiffTest jam_collections

/-- The case tags this module checks. -/
def tags : List String :=
  ["coll_map", "coll_set", "coll_sort", "coll_map_from_sorted", "coll_set_from_sorted"]

def u32Of (s : String) : Option U32 := do
  let x ← s.toNat?
  if x < 2 ^ 32 then some ⟨BitVec.ofNat 32 x⟩ else none

def hashOf (s : String) : Option (Array U8 32#usize) := do
  let l := (← parseHex s).map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (32#usize).val then some (Array.make 32#usize l h) else none

def hexOf (a : Array U8 32#usize) : String :=
  String.join (a.val.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.mk [d (b.val / 16), d (b.val % 16)])

def okv {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

def listOf (s : String) : List String := if s == "-" then [] else s.splitOn ","

def joinOr (xs : List String) : String := if xs.isEmpty then "-" else ",".intercalate xs

/-- Replay map operations; the results, one per operation, in the Rust format. -/
def mapRun : List String → SortedMap U32 U32 → Option (List String × SortedMap U32 U32)
  | [], m => some ([], m)
  | op :: ops, m => do
    let c := op.front
    let arg := (op.drop 1).toString
    let (r, m') ← match c with
      | 'i' => do
        let [k, v] := arg.splitOn "." | none
        pure ("-", ← okv (SortedMap.insert U32.Insts.Jam_collectionsKey m (← u32Of k) (← u32Of v)))
      | 'r' => do
        let (b, m') ← okv (SortedMap.remove U32.Insts.Jam_collectionsKey core.clone.CloneU32 m
          (← u32Of arg))
        pure (if b then "1" else "0", m')
      | 'g' => do
        let o ← okv (SortedMap.get U32.Insts.Jam_collectionsKey m (← u32Of arg))
        pure (o.elim "n" (fun v => toString v.val), m)
      | 'c' => do
        let b ← okv (SortedMap.contains U32.Insts.Jam_collectionsKey m (← u32Of arg))
        pure (if b then "1" else "0", m)
      | _ => none
    let (rs, m'') ← mapRun ops m'
    pure (r :: rs, m'')

/-- Replay set operations. -/
def setRun : List String → SortedSet (Array U8 32#usize) →
    Option (List String × SortedSet (Array U8 32#usize))
  | [], s => some ([], s)
  | op :: ops, s => do
    let c := op.front
    let h ← hashOf (op.drop 1).toString
    let inst := ArrayU832.Insts.Jam_collectionsKey
    let (r, s') ← match c with
      | 'i' => do pure ("-", ← okv (SortedSet.insert inst s h))
      | 'r' => do
        let (b, s') ← okv (SortedSet.remove inst s h)
        pure (if b then "1" else "0", s')
      | 'c' => do
        let b ← okv (SortedSet.contains inst s h)
        pure (if b then "1" else "0", s)
      | _ => none
    let (rs, s'') ← setRun ops s'
    pure (r :: rs, s'')

def numsOf (v : alloc.vec.Vec U32) : String := joinOr (v.val.map fun x => toString x.val)

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["coll_map", ops, res, es, n] => do
    let (rs, m) ← mapRun (listOf ops) (alloc.vec.Vec.new _)
    let len ← okv (SortedMap.len U32.Insts.Jam_collectionsKey m)
    let es' := joinOr (m.val.map fun e => s!"{e.key.val}.{e.value.val}")
    pure (joinOr rs == res && es' == es && toString len.val == n)
  | ["coll_set", ops, res, es] => do
    let (rs, s) ← setRun (listOf ops) (alloc.vec.Vec.new _)
    pure (joinOr rs == res && joinOr (s.val.map hexOf) == es)
  | ["coll_sort", xs, sorted, dedup] => do
    let v ← sliceU32 (← parseNums xs)
    let a ← okv (merge_sort U32.Insts.Jam_collectionsKey v)
    let b ← okv (sort_dedup U32.Insts.Jam_collectionsKey v)
    pure (numsOf a == sorted && numsOf b == dedup)
  | ["coll_map_from_sorted", ks, b] => do
    let es ← (← parseNums ks).mapM fun k => do
      let x ← u32Of (toString k)
      pure ({ key := x, value := x } : Entry U32 U32)
    if h : es.length ≤ Usize.max then
      let o ← okv (SortedMap.from_sorted U32.Insts.Jam_collectionsKey (alloc.vec.Vec.from es h))
      pure (o.isSome == (b == "1"))
    else none
  | ["coll_set_from_sorted", hs, b] => do
    let l ← (listOf hs).mapM hashOf
    if h : l.length ≤ Usize.max then
      let o ← okv (SortedSet.from_sorted ArrayU832.Insts.Jam_collectionsKey (alloc.vec.Vec.from l h))
      pure (o.isSome == (b == "1"))
    else none
  | _ => none

end DiffTest.JamCollections
