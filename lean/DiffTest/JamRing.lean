import DiffTest.Common
import Generated.JamRing.Funs
import Bridge.Shake128

/-! Differential cases for `crates/jam-ring` (written by `crates/jam-difftest/src/ring.rs`):
`ring_root <srs> <ring_size> <keys> <root>`, the SRS parsed by the generated `srs.parse` and the
root computed by `root.root_with` with the GP v0.8.1 constants; `ring_verify <srs> <ring_size> <root>
<ctx> <msg> <proof> <0|1>`, the generated `verify.verify081` with jam-lean's SHA-512 and SHAKE128
(`Bridge.sha512Inst`, `Bridge.shake128Inst`). Empty octet strings are `-`. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamRing

open DiffTest jam_ring

/-- The case tags this module checks. -/
def tags : List String := ["ring_root", "ring_decode", "ring_interp", "ring_verify"]

/-- 32-octet keys from concatenated octets. -/
def keysOf (bs : List Nat) : Option (Slice (Std.Array U8 32#usize)) := do
  if bs.length % 32 != 0 then none
  let ks ← (List.range (bs.length / 32)).mapM fun i =>
    let l := ((bs.drop (32 * i)).take 32).map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
    if h : l.length = (32#usize).val then some (Std.Array.make 32#usize l h) else none
  if h : ks.length ≤ Usize.max then some (Slice.from ks h) else none

/-- The 32 little-endian octets of an element, from the generated `fr.to_le`. -/
def leOf (x : jam_crypto_field.fr.Fr) : Option (List Nat) :=
  match (jam_crypto_field.fr.to_le x).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

/-- Elements from concatenated 32-octet little-endian encodings (each below $r$). -/
def elemsOf (bs : List Nat) : Option (Slice jam_crypto_field.fr.Fr) := do
  if bs.length % 32 != 0 then none
  let sl ← sliceOf bs
  let xs ← (List.range (bs.length / 32)).mapM fun i =>
    match (jam_crypto_field.fr.from_le_checked sl ⟨BitVec.ofNat _ (32 * i)⟩).match with
    | .ok (some x) => some x
    | _ => none
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["ring_root", s, n, k, r] => do
    let ss ← sliceOf (← parseHex s)
    let rs ← n.toNat?
    let keys ← keysOf (← parseHex k)
    let want ← parseHex r
    if h : rs ≤ Usize.max then
      match (srs.parse ss).match with
      | .ok none => pure (r == "-")
      | .ok (some S) =>
        match (do let pad ← curve.padding; let bb ← curve.blinding_base
                  root.root_with S ⟨BitVec.ofNat _ rs⟩ keys pad bb).match with
        | .ok out => pure (out.val.map (·.val) == want)
        | _ => some false
      | _ => some false
    else none
  | ["ring_decode", k, xy] => do
    let kb ← parseHex k
    let l := kb.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
    if h : l.length = (32#usize).val then
      match (curve.decode (Std.Array.make 32#usize l h)).match with
      | .ok none => pure (xy == "-")
      | .ok (some p) => pure (some ((← leOf p.x) ++ (← leOf p.y)) == parseHex xy)
      | _ => some false
    else none
  | ["ring_interp", e, c] => do
    let es ← elemsOf (← parseHex e)
    match (ntt.interpolate es).match with
    | .ok v => do
      let out ← v.val.mapM leOf
      pure (some out.flatten == parseHex c)
    | _ => some false
  | ["ring_verify", s, n, r, c, m, p, b] => do
    let ss ← sliceOf (← parseHex s)
    let rs ← n.toNat?
    let rb ← sliceOf (← parseHex r)
    let cb ← sliceOf (← parseHex c)
    let mb ← sliceOf (← parseHex m)
    let pb ← sliceOf (← parseHex p)
    if h : rs ≤ Usize.max then
      match (srs.parse ss).match with
      | .ok none => pure (b == "0")
      | .ok (some S) =>
        match (verify.verify081 Bridge.sha512Inst Bridge.shake128Inst S ⟨BitVec.ofNat _ rs⟩ rb cb mb pb).match with
        | .ok v => pure ((if v then "1" else "0") == b)
        | _ => some false
      | _ => some false
    else none
  | _ => none

end DiffTest.JamRing
