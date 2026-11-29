import DiffTest.Common
import Generated.JamPvm.Funs

/-! Differential cases for `crates/jam-pvm/src/pmem.rs` (written by
`crates/jam-difftest/src/pvm_pmem.rs`): the generated page-memory functions on a memory built from
page modes and octet writes. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvmPMem

open DiffTest jam_pvm jam_pvm.memory jam_pvm.pmem

def tags : List String := ["pvm_pmem"]

def okv {α} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

def u32of (n : Nat) : Option U32 := if n < 2 ^ 32 then some ⟨BitVec.ofNat 32 n⟩ else none
def u64of (n : Nat) : Option U64 := if n < 2 ^ 64 then some ⟨BitVec.ofNat 64 n⟩ else none
def usizeOf (n : Nat) : Option Usize := if n < 2 ^ 32 then some ⟨BitVec.ofNat _ n⟩ else none

def items (s : String) : List String := if s == "-" then [] else s.splitOn ","

def pair (s : String) : Option (String × String) :=
  match s.splitOn ":" with
  | [a, b] => some (a, b)
  | _ => none

/-- The memory built from `pages` then `writes`, with the generated functions. -/
def build (pages writes : String) : Option PMem := do
  let mut m ← okv PMem.empty
  for p in items pages do
    let (ai, acc) ← pair p
    let an ← u32of (← ai.toNat?)
    let a ← if acc == "w" then some Perm.Write else if acc == "r" then some Perm.Read
      else if acc == "n" then some Perm.None else none
    m ← okv (PMem.set_page m an a)
  for wr in items writes do
    let (ai, vi) ← pair wr
    m ← okv (PMem.write m (← u32of (← ai.toNat?)) ⟨BitVec.ofNat 8 (← vi.toNat?)⟩)
  pure m

def checkStr : MemCheck → String
  | .Ok => "ok"
  | .Panic => "panic"
  | .Fault a => s!"fault:{a.val}"

def hexOf (bs : List Nat) : String :=
  if bs.isEmpty then "-" else
  String.join (bs.map fun b =>
    let d (x : Nat) : Char := if x < 10 then Char.ofNat (x + 48) else Char.ofNat (x + 87)
    String.mk [d (b / 16), d (b % 16)])

def readN (m : PMem) (a : U32) (n : Usize) : Option String := do
  let v ← okv (PMem.read_n m a n (alloc.vec.Vec.new _))
  pure (hexOf (v.val.map (·.val)))

def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["pvm_pmem", pages, writes, "exc", start, n, w, res] => do
    let m ← build pages writes
    let c ← okv (PMem.memory_exception m (← u64of (← start.toNat?)) (← u64of (← n.toNat?)) (w == "1"))
    pure (checkStr c == res)
  | ["pvm_pmem", pages, writes, "load", a, n, x] => do
    let m ← build pages writes
    let r ← okv (PMem.load m (← u32of (← a.toNat?)) (← usizeOf (← n.toNat?)))
    pure (toString r.val == x)
  | ["pvm_pmem", pages, writes, "readn", a, n, h] => do
    let m ← build pages writes
    pure ((← readN m (← u32of (← a.toNat?)) (← usizeOf (← n.toNat?))) == h)
  | ["pvm_pmem", pages, writes, "store", a, n, v, h] => do
    let m ← build pages writes
    let av ← u32of (← a.toNat?)
    let nv ← n.toNat?
    let m' ← okv (PMem.store m av (← usizeOf nv) (← u64of (← v.toNat?)))
    let a1 ← u32of ((av.val + 2 ^ 32 - 1) % 2 ^ 32)
    pure ((← readN m' a1 (← usizeOf (nv + 2))) == h)
  | _ => none

end DiffTest.JamPvmPMem
