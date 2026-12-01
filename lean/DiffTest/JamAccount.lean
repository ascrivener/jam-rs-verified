import DiffTest.Common
import Generated.JamAccount.Funs
import JAM.Blake2b

/-! Differential cases for `crates/jam-account` (written by `crates/jam-difftest/src/account.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamAccount

open DiffTest jam_account

/-- The case tags this module checks. -/
def tags : List String :=
  ["acct_encode_slots", "acct_decode_slots", "acct_write_fp", "acct_req_fp", "acct_threshold",
   "acct_available", "acct_storage_key", "acct_request_key", "acct_ops", "acct_supervisor"]

/-- The hash parameter on the Lean side: jam-lean's own $\mathcal{H}$ (`JAM.Blake2b.hash256`), so the
    hashing cases also check the Rust `blake2` crate against it. -/
def blake2bInst : jam_hash.Blake2b256 Unit where
  hash256 m :=
    let d := (JAM.Blake2b.hash256
      ⟨(m.val.map fun b => UInt8.ofNat b.val).toArray⟩).toList.map
        fun b => (⟨BitVec.ofNat 8 b.toNat⟩ : U8)
    if h : d.length = (32#usize).val then .ok (Array.make 32#usize d h) else .fail .panic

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

def arrOf (n : Usize) (bs : List Nat) : Option (Array U8 n) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = n.val then some (Array.make n l h) else none

def hexStr (bs : List Nat) : String :=
  if bs.isEmpty then "-" else
  String.join (bs.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.mk [d (b / 16), d (b % 16)])

def colon (xs : List Nat) : String := if xs.isEmpty then "-" else ":".intercalate (xs.map toString)

def optSlots (o : Option (alloc.vec.Vec U32)) : String :=
  match o with
  | none => "x"
  | some t => "s" ++ colon (t.val.map (·.val))

def optPair (o : Option (U32 × U64)) : String :=
  match o with
  | none => "x"
  | some (i, o) => s!"{i.val}.{o.val}"

def emptyAccount : ServiceAccount :=
  { entries := alloc.vec.Vec.new _, preimages := alloc.vec.Vec.new _, items := 0#u32,
    octets := 0#u64, gratis := 0#u64, code_hash := Array.repeat 32#usize 0#u8, balance := 0#u64,
    supervisor := 0#u32, supervisor_created := 0#u32, supervisor_balance := 0#u64,
    min_acc_gas := 0#u64, min_memo_gas := 0#u64, created := 0#u32, last_acc := 0#u32,
    parent := 0#u32 }

/-- Replay account operations (see `crates/jam-difftest/src/account.rs`). -/
def opsRun : List String → ServiceAccount → Option (List String × ServiceAccount)
  | [], a => some ([], a)
  | op :: ops, a => do
    let c := op.front
    let args := (op.drop 1).toString.splitOn "."
    let (r, a') ← match c, args with
      | 'w', [k, v] => do
        let (b, a') ← okv (ServiceAccount.storage_write blake2bInst a (← sliceOf (← parseHex k))
          (← sliceOf (← parseHex v)))
        pure (if b then "1" else "0", a')
      | 'g', [k] => do
        let o ← okv (ServiceAccount.storage_get blake2bInst a (← sliceOf (← parseHex k)))
        pure (o.elim "n" (fun v => hexStr (v.val.map (·.val))), a)
      | 'p', [p] => do
        let bs ← parseHex p
        let h ← okv (blake2bInst.hash256 (← sliceOf bs))
        let m ← okv (jam_collections.SortedMap.insert jam_collections.ArrayU832.Insts.Jam_collectionsKey
          a.preimages h (← vecOf bs))
        pure ("-", { a with preimages := m })
      | 's', [h, z, t] => do
        let ts ← if t == "-" then some [] else (t.splitOn ":").mapM String.toNat?
        let (b, a') ← okv (ServiceAccount.request_set blake2bInst a (← arrOf 32#usize (← parseHex h))
          (← u32Of z) (← sliceU32 ts))
        pure (if b then "1" else "0", a')
      | 'q', [h, z] => do
        let o ← okv (ServiceAccount.request_get blake2bInst a (← arrOf 32#usize (← parseHex h))
          (← u64Of z))
        pure (optSlots o, a)
      | 'e', [h, z] => do
        let a' ← okv (ServiceAccount.request_erase blake2bInst a (← arrOf 32#usize (← parseHex h))
          (← u32Of z))
        pure ("-", a')
      | 'l', [h, t] => do
        let o ← okv (ServiceAccount.historical_lookup blake2bInst a (← u32Of t)
          (← arrOf 32#usize (← parseHex h)))
        pure (o.elim "n" (fun v => hexStr (v.val.map (·.val))), a)
      | _, _ => none
    let (rs, a'') ← opsRun ops a'
    pure (r :: rs, a'')

/-- An accounts dictionary from `id.supervisor.supcreated.created` entries, inserted in order. -/
def accountsOf (s : String) : Option (jam_collections.SortedMap U32 ServiceAccount) := do
  let es := if s == "-" then [] else s.splitOn ","
  es.foldlM (fun d e => do
    let [id, su, sc, cr] := e.splitOn "." | none
    let a := { emptyAccount with supervisor := ← u32Of su, supervisor_created := ← u32Of sc,
                                 created := ← u32Of cr }
    okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d (← u32Of id) a))
    (alloc.vec.Vec.new _)

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["acct_encode_slots", t, out] => do
    let r ← okv (encode_slots (← sliceU32 (← parseNums t)))
    pure (r.val.map (·.val) == (← parseHex out))
  | ["acct_decode_slots", v, out] => do
    let r ← okv (decode_slots (← sliceOf (← parseHex v)))
    pure (optSlots r == out)
  | ["acct_write_fp", i, o, k, old, v, out] => do
    let oldv ← if old == "-" then some none else some (some (← u64Of old))
    let r ← okv (write_footprint (← u32Of i) (← u64Of o) (← u64Of k) oldv (← u64Of v))
    pure (optPair r == out)
  | ["acct_req_fp", i, o, ex, z, out] => do
    let r ← okv (request_footprint (← u32Of i) (← u64Of o) (ex == "1") (← u32Of z))
    pure (optPair r == out)
  | ["acct_threshold", i, o, g, out] => do
    let r ← okv (threshold (← u32Of i) (← u64Of o) (← u64Of g))
    pure (toString r.val == out)
  | ["acct_available", l, t, b] => do
    let r ← okv (available_at (← sliceU32 (← parseNums l)) (← u32Of t))
    pure (r == (b == "1"))
  | ["acct_storage_key", k, out] => do
    let r ← okv (storage_key blake2bInst (← sliceOf (← parseHex k)))
    pure (r.val.map (·.val) == (← parseHex out))
  | ["acct_request_key", h, z, out] => do
    let r ← okv (request_key blake2bInst (← arrOf 32#usize (← parseHex h)) (← u32Of z))
    pure (r.val.map (·.val) == (← parseHex out))
  | ["acct_ops", init, ops, res, fp] => do
    let [i0, o0] := init.splitOn "." | none
    let (rs, a) ← opsRun (ops.splitOn ",") { emptyAccount with items := ← u32Of i0, octets := ← u64Of o0 }
    pure (",".intercalate rs == res && s!"{a.items.val}.{a.octets.val}" == fp)
  | ["acct_supervisor", ds, s, out] => do
    let r ← okv (effective_supervisor (← accountsOf ds) (← u32Of s))
    pure (toString r.val == out)
  | _ => none

end DiffTest.JamAccount
