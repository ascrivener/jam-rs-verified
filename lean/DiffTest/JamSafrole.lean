import DiffTest.Common
import DiffTest.JamAccount
import Generated.JamSafrole.Funs
import Bridge.JamSafrole

/-! Differential cases for `crates/jam-safrole` (written by `crates/jam-difftest/src/safrole.rs`).

The Bandersnatch primitives are the same deterministic toy on both sides: here a `JAM.Crypto`
(`toyC`), run through `Bridge.modelVrf` / `Bridge.modelRing`, so these cases also exercise the
model instances of the satisfiability witnesses. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamSafrole

open DiffTest jam_safrole

/-- The case tags this module checks. -/
def tags : List String := ["saf", "sealv"]

/-- The toy crypto (see `safrole.rs`). -/
def toyC : JAM.Crypto where
  edVerify _ _ _ := false
  bsVerify key ctx msg sig := ((sig.headD 0).toNat + (key.headD 0).toNat + ctx.length + msg.length) % 5 != 0
  bsOut sig := sig.take 32
  bsRingRoot ks := ks.map (·.headD 0)
  bsRingVerify root ctx msg proof :=
    ((proof.headD 0).toNat + (ctx.getLast?.getD 0).toNat + root.length + msg.length) % 7 != 0
  bsRingOut p := (p.drop 1).take 32

/-- Blake2b-256 on the Lean side: jam-lean's own $\mathcal{H}$ (as in the account cases). -/
def blakeInst : jam_hash.Blake2b256 Unit := ⟨DiffTest.JamAccount.blake2bInst.hash256⟩

def okv {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

def u8 (x : Nat) : U8 := ⟨BitVec.ofNat 8 x⟩

def arr (n : Usize) (l : List Nat) : Option (Std.Array U8 n) :=
  let l' := l.map u8
  if h : l'.length = n.val then some (Std.Array.make n l' h) else none

def vec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

def hashL (x : Nat) : List Nat := (List.range 32).map fun j => (x + 7 * j) % 256
def hashA (x : Nat) : Option (Std.Array U8 32#usize) := arr 32#usize (hashL x)
def keyA (x : Nat) : Option (Std.Array U8 336#usize) :=
  arr 336#usize ((List.range 336).map fun j => let jj := j % 256; (x * (jj ||| 1) + jj) % 256)
def proofA (x p0 : Nat) : Option (Std.Array U8 784#usize) :=
  arr 784#usize (p0 :: hashL x ++ List.replicate 751 0)
def sigA (x : Nat) : Option (Std.Array U8 96#usize) := arr 96#usize (hashL x ++ List.replicate 64 0)

def u32Of (s : String) : Option U32 := do
  let x ← s.toNat?
  if x < 2 ^ 32 then some ⟨BitVec.ofNat 32 x⟩ else none

def parts (s : String) (sep : String := ",") : List String := if s == "-" then [] else s.splitOn sep

def hexL (bs : List U8) : String :=
  if bs.isEmpty then "-" else
  String.join (bs.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b.val / 16), d (b.val % 16)])

def join {α : Type} (xs : List α) (f : α → String) : String :=
  if xs.isEmpty then "-" else ",".intercalate (xs.map f)

def ticketS (t : jam_codec.Ticket) : String := s!"{hexL t.id.val}.{t.attempt.val}"

def sealS : SealKeys → String
  | .Tickets t => "T" ++ join t.val ticketS
  | .Keys k => "K" ++ join k.val (fun h => hexL h.val)

def errIndex : SafroleError → Nat
  | .BadSlot => 0 | .UnexpectedTicket => 1 | .BadTicketOrder => 2 | .BadTicketProof => 3
  | .BadTicketAttempt => 4 | .DuplicateTicket => 5 | .UselessTicket => 6

def nullL : List U8 := (List.range 336).map fun j => u8 (if j = 32 then 2 else 0)

def keyName (pool : List (Std.Array U8 336#usize)) (k : Std.Array U8 336#usize) : String :=
  if k.val = nullL then "n" else
  match pool.findIdx? (fun p => p.val = k.val) with
  | some i => toString i
  | none => "?"

/-- Seal keys from `T<x.a,…>` or `K<x,…>`. -/
def sealKeysOf (s : String) : Option SealKeys := do
  let c := s.front
  let rest := (s.drop 1).toString
  if c == 'T' then
    let ts ← (parts rest).mapM fun e => do
      let [x, a] := e.splitOn "." | none
      pure ({ id := ← hashA (← x.toNat?), attempt := u8 (← a.toNat?) } : jam_codec.Ticket)
    pure (.Tickets (← vec ts))
  else if c == 'K' then
    let ks ← (parts rest).mapM fun x => do hashA (← x.toNat?)
    pure (.Keys (← vec ks))
  else none

def keysOf (s : String) : Option (List (Std.Array U8 336#usize)) :=
  (parts s).mapM fun x => do keyA (← x.toNat?)

def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["saf", e, y, k, tau, eta, prev, active, pending, staging, acc, sk, root, slot, entropy, proofs, offs, out] => do
    let params : Params := { epoch_len := ← u32Of e, tail_start := ← u32Of y, max_block_tickets := ← u32Of k }
    let etas ← (parts eta).mapM fun x => do hashA (← x.toNat?)
    let etaArr ← if h : etas.length = (4#usize).val then some (Std.Array.make 4#usize etas h) else none
    let prevK ← keysOf prev
    let activeK ← keysOf active
    let pendingK ← keysOf pending
    let stagingK ← keysOf staging
    let accT ← (parts acc).mapM fun t => do
      let [x, a] := t.splitOn "." | none
      pure ({ id := ← hashA (← x.toNat?), attempt := u8 (← a.toNat?) } : jam_codec.Ticket)
    let rootL ← (parts root).mapM String.toNat?
    let s : SafroleState := {
      tau := ← u32Of tau, eta := etaArr, prev := ← vec prevK, active := ← vec activeK,
      pending := ← vec pendingK, staging := ← vec stagingK, accumulator := ← vec accT,
      seal_keys := ← sealKeysOf sk, ring_root := ← vec (rootL.map u8) }
    let tps ← (parts proofs).mapM fun t => do
      let [x, p0, a] := t.splitOn "." | none
      pure ({ attempt := u8 (← a.toNat?), proof := ← proofA (← x.toNat?) (← p0.toNat?) } : jam_codec.TicketProof)
    let offL ← (parts offs).mapM fun o => do
      let x ← (o.drop 1).toString.toNat?
      if o.front == 'k' then do
        let kk ← keyA x
        okv (key_ed kk)
      else hashA x
    let slotV ← u32Of slot
    let entV ← hashA (← entropy.toNat?)
    let tpsV ← vec tps
    let offV ← vec offL
    let i : SafroleInput := { slot := slotV, entropy := entV, tickets := tpsV, offenders := offV }
    let pool := prevK ++ activeK ++ pendingK ++ stagingK
    let r ← okv (safrole blakeInst (Bridge.modelVrf toyC) (Bridge.modelRing toyC) () params s i)
    let got := match r with
      | .Err err => s!"E{errIndex err}"
      | .Ok (s2, o) =>
        let em := match o.epoch_mark with
          | none => "-"
          | some m => s!"{hexL m.entropy.val}:{hexL m.tickets_entropy.val}:" ++
              join m.validators.val (fun v => hexL v.bandersnatch.val ++ hexL v.ed25519.val)
        let tm := match o.tickets_mark with
          | none => "x"
          | some t => "m" ++ join t.val ticketS
        "/".intercalate [toString s2.tau.val, join s2.eta.val (fun h => hexL h.val),
          join s2.prev.val (keyName pool), join s2.active.val (keyName pool),
          join s2.pending.val (keyName pool), join s2.staging.val (keyName pool),
          join s2.accumulator.val ticketS, sealS s2.seal_keys, hexL s2.ring_root.val, em, tm, "ok"]
    pure (got == out)
  | ["sealv", e, sk, eta3, author, slot, unsigned, sx, vx, out] => do
    let params : Params := { epoch_len := ← u32Of e, tail_start := ⟨0⟩, max_block_tickets := ⟨0⟩ }
    let b ← okv (seal_valid (Bridge.modelVrf toyC) params (← sealKeysOf sk) (← hashA (← eta3.toNat?))
      (← hashA (← author.toNat?)) (← u32Of slot) (← sliceOf (← parseHex unsigned)) (← sigA (← sx.toNat?))
      (← sigA (← vx.toNat?)))
    pure ((if b then "1" else "0") == out)
  | _ => none

end DiffTest.JamSafrole
