import JamCrypto.ThinVrf

/-! # The crypto oracle

Reads case lines written by `crates/jam-difftest` (one case per line, the tag first, empty octet
strings as `-`) and checks the Rust's result against jam-lean's reference function, compiled:

* `bs_h2c <data> <point>`: `encode (Thin.hashToCurve data .vectors)` (`-` if none).
* `bs_verify <key> <ctx> <msg> <sig> <0|1>`: `Thin.verify key ctx msg sig .vectors`.
* `bs_output <sig> <out>`: `Thin.vrfOutput sig`.

Lines with other tags are skipped (and counted). Exit code 1 if any case disagrees or does not
parse. -/

namespace Oracle

open JamCrypto JamCrypto.Bandersnatch

/-- Octets from lowercase hex; `-` is the empty string. -/
def parseHex (s : String) : Option (List UInt8) :=
  if s == "-" then some [] else
  let cs := s.toList
  if cs.length % 2 != 0 then none else
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let rec go : List Char → Option (List UInt8)
    | a :: b :: rest => do pure (UInt8.ofNat ((← digit a) * 16 + (← digit b)) :: (← go rest))
    | _ => some []
  go cs

/-- Check one case: `none` if the tag is not ours, `some none` if it does not parse, else
    `some (some agrees)`. -/
def check (ws : List String) : Option (Option Bool) :=
  match ws with
  | ["bs_h2c", d, p] => some do
    let d ← parseHex d
    match Thin.hashToCurve d .vectors with
    | none => pure (p == "-")
    | some pt => pure (some (encode pt) == parseHex p)
  | ["bs_verify", k, c, m, s, b] => some do
    let r := Thin.verify (← parseHex k) (← parseHex c) (← parseHex m) (← parseHex s) .vectors
    pure ((if r then "1" else "0") == b)
  | ["bs_output", s, o] => some do
    pure (some (Thin.vrfOutput (← parseHex s)) == parseHex o)
  | _ => none

end Oracle

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "usage: oracle CASES [TAG,TAG,…]"; return 2
  -- The expected tags (comma-separated): each must check at least one case, so a tag the Rust
  -- stopped emitting (or misspelled) fails instead of passing vacuously.
  let expected := match args.drop 1 with
    | t :: _ => (t.splitOn ",").filter (· ≠ "")
    | [] => []
  let lines := (← IO.FS.lines path).toList.filter (· ≠ "")
  let mut checked := 0
  let mut skipped := 0
  let mut bad := 0
  let mut seen : List String := []
  for l in lines do
    let ws := l.splitOn " "
    match Oracle.check ws with
    | none => skipped := skipped + 1
    | some (some true) =>
      checked := checked + 1
      seen := ws.headD "" :: seen
    | some r =>
      checked := checked + 1
      seen := ws.headD "" :: seen
      bad := bad + 1
      IO.eprintln s!"{if r.isNone then "unparsed" else "DISAGREES"}: {l.take 120}"
  IO.println s!"{checked} cases checked against jam-lean, {bad} failures ({skipped} other lines skipped)"
  let empty := expected.filter (fun t => !seen.contains t)
  for t in empty do
    IO.eprintln s!"expected tag {t} checked no cases"
  return if bad == 0 && empty.isEmpty then 0 else 1
