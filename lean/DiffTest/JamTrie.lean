import DiffTest.Common
import Generated.JamTrie.Funs
import JAM.Blake2b

/-! Differential cases for `crates/jam-trie` (written by `crates/jam-difftest/src/trie.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamTrie

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["trie_branch", "trie_leaf", "trie_bit"]

/-- An Aeneas `u8` array of length `n` holding `bs`; `none` on a length mismatch. -/
def arrOf (n : Usize) (bs : List Nat) : Option (Array U8 n) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = n.val then some (Array.make n l h) else none

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- The hash parameter of `jam_trie` on the Lean side: jam-lean's own $\mathcal{H}$
    (`JAM.Blake2b.hash256`), so the hashing cases also check the Rust `blake2` crate against it. -/
def blake2bInst : jam_trie.Hasher Unit where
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
  | _ => none

end DiffTest.JamTrie
