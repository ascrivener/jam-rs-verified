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
`lake exe difftest cases.txt` (compiled; `lake env lean --run DiffTest.lean cases.txt` also works) runs the generated functions (`Generated/`) on the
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

/-- One result per line, in order: `some true` (same as the Rust), `some false` (different), or
    `none` (no checker or does not parse), with the nanoseconds the line took (`IO.lazyPure` keeps
    the check between the two clock reads). -/
def runLines (lines : Array String) : IO (Array (Option Bool × Nat)) :=
  lines.mapM fun line => do
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure fun _ => runLine line
    let t1 ← IO.monoNanosNow
    pure (r, t1 - t0)

/-- Nanoseconds as seconds with one decimal. -/
def secs (ns : Nat) : String :=
  let ds := ns / 100000000
  s!"{ds / 10}.{ds % 10}"

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: difftest CASES"; return 2
  let lines := ((← IO.FS.lines path).filter (· ≠ ""))
  -- Run the lines in `jobs` parallel tasks (DIFFTEST_JOBS, default 4): line i goes to task i % jobs.
  -- Every line is checked exactly once, by the same `runLine`; only the scheduling is parallel.
  let jobs := max 1 (((← IO.getEnv "DIFFTEST_JOBS").bind String.toNat?).getD 4)
  let shards := (List.range jobs).toArray.map fun k =>
    (List.range lines.size).toArray.filter (· % jobs == k) |>.map (lines[·]!)
  let tasks ← shards.mapM fun sh => IO.asTask (prio := .dedicated) (runLines sh)
  let results ← tasks.mapM fun t => do IO.ofExcept (← IO.wait t)
  let mut bad := 0
  let mut checked := 0
  -- Per tag: (cases, passes, nanoseconds), printed so runs can be compared tag by tag and CI's
  -- shards balanced by time (scripts/difftest-shards.py).
  let mut counts : Std.HashMap String (Nat × Nat × Nat) := {}
  for (sh, rs) in shards.zip results do
    for (line, (r, ns)) in sh.zip rs do
      checked := checked + 1
      let tag := (line.splitOn " ").headD ""
      let (n, ok, t) := counts.getD tag (0, 0, 0)
      match r with
      | some true => counts := counts.insert tag (n + 1, ok + 1, t + ns)
      | some false =>
        counts := counts.insert tag (n + 1, ok, t + ns); bad := bad + 1
        IO.eprintln s!"MISMATCH {line}"
      | none =>
        counts := counts.insert tag (n + 1, ok, t + ns); bad := bad + 1
        IO.eprintln s!"UNPARSED {line}"
  if checked != lines.size then
    IO.eprintln s!"internal error: {checked} results for {lines.size} cases"; return 1
  -- The time is summed over the tag's cases (task time, so about `jobs` times its share of the
  -- wall time).
  for (tag, (n, ok, t)) in counts.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"  {tag}: {ok}/{n} passed, {secs t} s"
  IO.println s!"{lines.size} cases, {bad} failures ({jobs} parallel tasks)"
  return if bad == 0 && lines.size > 0 then 0 else 1
