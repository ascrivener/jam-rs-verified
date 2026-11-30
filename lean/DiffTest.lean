import DiffTest.JamCodec
import DiffTest.JamShuffle
import DiffTest.JamPvm
import DiffTest.JamPvmMemory
import DiffTest.JamPvmBlob
import DiffTest.JamPvmGas
import DiffTest.JamPvmExecMem
import DiffTest.JamTrie
import DiffTest.JamCollections
import DiffTest.JamCryptoField
import DiffTest.JamBandersnatch
import DiffTest.JamWork
import DiffTest.JamAuthorization
import DiffTest.JamHash
import DiffTest.JamBlock
import DiffTest.JamAccount
import DiffTest.JamRing
import DiffTest.JamEd25519
import DiffTest.JamBlocks
import DiffTest.JamAssurances
import DiffTest.JamReports
import DiffTest.JamStatistics
import DiffTest.JamAccumulate
import DiffTest.JamAccSeq
import DiffTest.JamDisputes
import DiffTest.JamHistory
import DiffTest.JamSafrole
import DiffTest.JamPreimages

/-! Differential test: the executable Lean that Aeneas generated against the compiled Rust.

`cargo run -p jam-difftest > cases.txt` writes the Rust outputs; then
`lake env lean --run DiffTest.lean cases.txt` runs the generated functions (`Generated/`) on the
same inputs and exits non-zero on any difference, or if a case does not parse or has no checker.

This checks the trusted base (rustc, Charon, Aeneas and its standard-library models) empirically:
the proofs in `Refines/` are about the generated Lean, and this shows it computes what the Rust
binary computes on the tested inputs.

Each crate's checker is `DiffTest/<Crate>.lean`; a new crate adds one import and one entry in
`checkers`. -/

/-- Each crate's case tags and checker. -/
def checkers : List (List String × (List String → Option Bool)) :=
  [(DiffTest.JamCodec.tags, DiffTest.JamCodec.runCase),
   (DiffTest.JamShuffle.tags, DiffTest.JamShuffle.runCase),
   (DiffTest.JamDisputes.tags, DiffTest.JamDisputes.runCase),
   (DiffTest.JamPvm.tags, DiffTest.JamPvm.runCase),
   (DiffTest.JamPvmMemory.tags, DiffTest.JamPvmMemory.runCase),
   (DiffTest.JamPvmBlob.tags, DiffTest.JamPvmBlob.runCase),
   (DiffTest.JamPvmGas.tags, DiffTest.JamPvmGas.runCase),
   (DiffTest.JamPvmExecMem.tags, DiffTest.JamPvmExecMem.runCase),
   (DiffTest.JamTrie.tags, DiffTest.JamTrie.runCase),
   (DiffTest.JamCollections.tags, DiffTest.JamCollections.runCase),
   (DiffTest.JamCryptoField.tags, DiffTest.JamCryptoField.runCase),
   (DiffTest.JamBandersnatch.tags, DiffTest.JamBandersnatch.runCase),
   (DiffTest.JamAuthorization.tags, DiffTest.JamAuthorization.runCase),
   (DiffTest.JamAccount.tags, DiffTest.JamAccount.runCase),
   (DiffTest.JamWork.tags, DiffTest.JamWork.runCase),
   (DiffTest.JamRing.tags, DiffTest.JamRing.runCase),
   (DiffTest.JamStatistics.tags, DiffTest.JamStatistics.runCase),
   (DiffTest.JamHash.tags, DiffTest.JamHash.runCase),
   (DiffTest.JamEd25519.tags, DiffTest.JamEd25519.runCase),
   (DiffTest.JamBlocks.tags, DiffTest.JamBlocks.runCase),
   (DiffTest.JamAssurances.tags, DiffTest.JamAssurances.runCase),
   (DiffTest.JamAccSeq.tags, DiffTest.JamAccSeq.runCase),
   (DiffTest.JamReports.tags, DiffTest.JamReports.runCase),
   (DiffTest.JamAccumulate.tags, DiffTest.JamAccumulate.runCase),
   (DiffTest.JamBlock.tags, DiffTest.JamBlock.runCase),
   (DiffTest.JamHistory.tags, DiffTest.JamHistory.runCase),
   (DiffTest.JamSafrole.tags, DiffTest.JamSafrole.runCase),
   (DiffTest.JamPreimages.tags, DiffTest.JamPreimages.runCase)]

/-- Run one case line: `none` if no checker takes its tag or it does not parse. -/
def runLine (line : String) : Option Bool := do
  let ws := line.splitOn " "
  let tag ← ws.head?
  let (_, run) ← checkers.find? (fun (ts, _) => ts.contains tag)
  run ws

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: DiffTest.lean CASES"; return 2
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut bad := 0
  for line in lines do
    match runLine line with
    | some true => pure ()
    | some false => bad := bad + 1; IO.eprintln s!"MISMATCH {line}"
    | none => bad := bad + 1; IO.eprintln s!"UNPARSED {line}"
  IO.println s!"{lines.size} cases, {bad} failures"
  return if bad == 0 && lines.size > 0 then 0 else 1
