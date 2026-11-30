import DiffTest.Common
import Generated.JamTrie.Funs
import JAM.Blake2b

/-! Differential cases for `crates/jam-trie` (written by `crates/jam-difftest/src/trie.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamTrie

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["trie_branch", "trie_leaf", "trie_bit", "trie_root", "trie_from_sorted"]

/-- An Aeneas `u8` array of length `n` holding `bs`; `none` on a length mismatch. -/
def arrOf (n : Usize) (bs : List Nat) : Option (Array U8 n) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = n.val then some (Array.make n l h) else none

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Trie entries from `key:value,…` in hex (`-` for none), as an Aeneas slice. -/
def entriesOf (es : String) : Option (Slice (Array U8 31#usize × alloc.vec.Vec U8)) := do
  let es ← if es == "-" then some [] else (es.splitOn ",").mapM fun e => do
    let [k, v] := e.splitOn ":" | none
    pure ((← arrOf 31#usize (← parseHex k)), (← vecOf (← parseHex v)))
  if h : es.length ≤ Usize.max then some (Slice.from es h) else none

/-- The hash parameter of `jam_trie` on the Lean side: jam-lean's own $\mathcal{H}$
    (`JAM.Blake2b.hash256`), so the hashing cases also check the proved Rust `jam_hash::Blake2b` against it. -/
def blake2bInst : jam_hash.Blake2b256 Unit where
  hash256 m :=
    let d := (JAM.Blake2b.hash256
      ⟨(m.val.map fun b => UInt8.ofNat b.val).toArray⟩).toList.map
        fun b => (⟨BitVec.ofNat 8 b.toNat⟩ : U8)
    if h : d.length = (32#usize).val then .ok (Array.make 32#usize d h) else .fail .panic

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["trie_branch", l, r, out] => do
    let res := jam_trie.branch (← arrOf _ (← parseHex l)) (← arrOf _ (← parseHex r))
    pure (okArr res == some (← parseHex out))
  | ["trie_leaf", k, v, out] => do
    let res := jam_trie.leaf blake2bInst (← arrOf _ (← parseHex k)) (← sliceOf (← parseHex v))
    pure (okArr res == some (← parseHex out))
  | ["trie_bit", k, i, b] => do
    let res := jam_trie.bit (← arrOf _ (← parseHex k)) ⟨BitVec.ofNat _ (← i.toNat?)⟩
    match res.match with
    | .ok x => pure (x == (b == "1"))
    | _ => pure false
  | ["trie_root", es, out] => do
    let res := jam_trie.root blake2bInst (← entriesOf es)
    pure (okArr res == some (← parseHex out))
  | ["trie_from_sorted", es, b] => do
    let d ← entriesOf es
    match (jam_trie.SortedEntries.from_sorted (alloc.vec.Vec.from d.val d.length_ineq)).match with
    | .ok o => pure (o.isSome == (b == "1"))
    | _ => pure false
  | _ => none

end DiffTest.JamTrie
