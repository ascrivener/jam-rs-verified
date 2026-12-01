import Spec.StateInv.Def
import Tests.TraceState
import Tests.V080

/-! `checkStateInv` on every state of the block-import traces (davxy/jam-test-vectors `traces/`,
v0.8.0, upgraded to v0.8.1 form by jam-lean's `upgradeRaw`): the genesis state and each step's
pre- and post-state, under the trace parameters (`Tests.V080.tiny080`).

Run: `lake env lean --run Tools/StateInvTraces.lean DIR` with DIR the `traces/` directory.
With `--v081`, DIR holds the real v0.8.1 traces (jam-test-vectors#117, head af66762): states are
decoded as they are, under `tiny081`. -/

open JAM JAM.TraceState Spec.StateInv

/-- The conjuncts that fail, by name. -/
def failing (p : Params) (σ : State) : List String :=
  (if checkRho p σ.avail then [] else ["S1 rho"]) ++
  (if checkPsi σ.disputes σ.tau then [] else
    [s!"S2 psi (τ={σ.tau}, |G|={σ.disputes.good.size}, |B|={σ.disputes.bad.size}, |W|={σ.disputes.wonky.size}, |O|={σ.disputes.offenders.size})"]) ++
  (if decide (σ.recent.belt.length ≤ σ.tau + 1) then [] else [s!"S3 belt (τ={σ.tau}, |belt|={σ.recent.belt.length})"]) ++
  (if checkReady p σ.ready then [] else
    [s!"S4 ready (|ω|={σ.ready.length}, max |q|={(σ.ready.map (·.length)).foldl max 0})"]) ++
  (if checkStats p σ then [] else [s!"S5 stats (τ={σ.tau})"]) ++
  (if checkReadyDeps p σ.ready then [] else ["S4a readyDeps"]) ++
  (if checkAccumulated p σ.accumulated then [] else
    [s!"S4b accumulated (|ξ|={σ.accumulated.length}, max={(σ.accumulated.map (·.size)).foldl max 0})"]) ++
  (if decide (Spec.Acc.total σ.accounts < 2 ^ 64) then [] else ["S6a balance"]) ++
  (if σ.accounts.toList.all (fun q => decide (q.2.minBalance ≤ q.2.balance + q.2.supervisorBalance) && decide (q.2.gratis < 2 ^ 64)) then [] else
    ["S6b deposit: " ++ toString (σ.accounts.toList.filter (fun q => !(decide (q.2.minBalance ≤ q.2.balance + q.2.supervisorBalance) && decide (q.2.gratis < 2 ^ 64)))
      |>.map (fun q => (q.1, q.2.minBalance, q.2.balance, q.2.supervisorBalance, q.2.gratis)))]) ++
  (if σ.accounts.toList.all (fun q => decide (q.2.entries.size ≤ q.2.items)) then [] else ["S6c footprint"]) ++
  (if decide (σ.alwaysAcc.size ≤ aaMax) then [] else ["R-c alwaysAcc"]) ++
  (if checkLengths p σ then [] else
    [s!"L1-L8 lengths (|κ|={σ.active.length}, |λ|={σ.prev.length}, |ι|={σ.staging.length}, " ++
      s!"|γP|={σ.pending.length}, |α|={σ.authPools.length}, |φ|={σ.authQueue.length}, " ++
      s!"|χA|={σ.assigners.length}, |γA|={σ.accumulator.length}, |γS|={σ.sealKeys.length}, " ++
      s!"|η|={σ.eta.length}, |βH|={σ.recent.history.length})"])

def checkRaw (p : Params) (what : String) (raw : RawState) : IO Bool := do
  match decodeState p raw.kvs with
  | .error e => IO.println s!"{what}: cannot decode: {e}"; return false
  | .ok σ =>
    let ok := checkStateInv p σ
    if !ok then IO.println s!"{what}: FAIL {failing p σ}"
    return ok

/-- The v0.8.1 trace chain: `Params.tiny` with 𝖦_A and 𝖦_I as Adam settled (2026-11-30, jam-lean
branch `claude/v081-vectors`). Neither enters `checkStateInv`. -/
def tiny081 : Params := { Params.tiny with reportAccGas := 10000000, packageAuthGas := 50000000 }

def main (args : List String) : IO UInt32 := do
  let v081 := args.contains "--v081"
  let dir : System.FilePath := (args.filter (· != "--v081")).headD "traces"
  let p := if v081 then tiny081 else V080.tiny080
  let names := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
  let mut total := 0
  let mut pass := 0
  for name in names do
    let tdir := dir / name
    let mut tt := 0
    let mut tp := 0
    match Decoder.run (genesis p) (← IO.FS.readBinFile (tdir / "genesis.bin")) >>= fun (_, r) => if v081 then pure r else upgradeRaw r with
    | .error e => IO.println s!"{name}/genesis: {e}"; tt := tt + 1
    | .ok raw =>
      tt := tt + 1
      if ← checkRaw p s!"{name}/genesis" raw then tp := tp + 1
    let files := ((← tdir.readDir).map (·.fileName)).filter (fun f => f.endsWith ".bin" && f != "genesis.bin")
      |>.qsort (· < ·)
    for f in files do
      let bytes ← IO.FS.readBinFile (tdir / f)
      let r : Except String Step := if v081 then Decoder.run (TraceState.step p) bytes
        else Decoder.run (V080.step080 p) bytes >>= fun (st, _) => upgradeStep st
      match r with
      | .error e => IO.println s!"{name}/{f}: {e}"; tt := tt + 2
      | .ok st =>
        tt := tt + 2
        if ← checkRaw p s!"{name}/{f} pre" st.pre then tp := tp + 1
        if ← checkRaw p s!"{name}/{f} post" st.post then tp := tp + 1
    IO.println s!"{name}: {tp}/{tt} states pass"
    total := total + tt
    pass := pass + tp
  IO.println s!"total: {pass}/{total} states pass"
  return 0
