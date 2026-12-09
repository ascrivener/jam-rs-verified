# The conformance-fuzzer target (`crates/jam-rs-target`)

jam-rs-verified's Rust block import (Gray Paper **v0.8.1**) as a target of the JAM conformance
fuzzer ([jam-fuzzing](https://github.com/jam-conformance/jam-fuzzing), fuzzer protocol v1).
Adam started this line of work on 2026-12-01, in this repository rather than a separate one.

The Rust here was written from the fuzzer protocol (`fuzz-proto/README.md`, `fuzz-v1.asn`) and the
Gray Paper. jam-lean's own target (jam-lean `target/`, `docs/fuzz-target.md`) was the reference for
behaviour only; no code from it or from any other implementation was used.

## What is proved and what is glue

| Part | Where | Status |
|---|---|---|
| Decoding the block of `ImportBlock` | `jam_codec::decode_block` | **proved**: refines jam-lean's `JAM.Block.decode` (`decode_block_spec`) |
| Block import Υ(σ, B) | `jam_block::import::import_block` with `jam_accumulate::invoke::Interp` as Ψ_M | **proved**: `Refines.JamBlock.Wrapper.import_block_spec_interp`; for a decoded block, `Refines.JamBlock.Decoded.import_block_spec_decoded`. It runs with the proved crypto the wrapper fixes (Blake2b, Keccak, Ed25519 ZIP-215 over SHA-512, the Bandersnatch Thin and ring VRFs) and computes the prior state root, H_X and the ring domain itself |
| State roots returned | `jam_block::serialize::state_root` | proved as part of the import theorem (the H_R check); the root of the post-state is the same function |
| Wire messages and framing | `src/wire.rs`, `src/reader.rs` | glue, unit-tested (`tests/protocol.rs`) |
| Key-values ↔ `State` | `src/kv.rs` (decode), `serialize_state` (encode) | glue: the decoder is the one the trace harness (`crates/jam-vectors/tests/traces.rs`) checks on every v0.8.1 trace state by round trip and root; component terms it reads (work reports, guarantees, tickets) go through the proved `jam_codec` decoders |
| Held states, ancestor set 𝐀, forks | `src/session.rs` | glue |
| Socket server, environment, logging | `src/main.rs`, `src/lib.rs` | glue |

**What the theorems' hypotheses mean here.** The import theorem assumes, among others,
`StateInv`/`StateInvR` of the prior state (README, jam-block preconditions rows). The target takes
the fuzzer's `Initialize` state as given: it does not check `StateInv`, so on a state the fuzzer
crafted outside the invariant the theorem says nothing, and the target still runs the same code.
States the target produces itself keep `StateInvR` by the theorem. The order parts of `StateInvR`
hold of every decoded state by construction (checked constructors). The ancestor set passed to
`import_block` is the retained headers of the parent's chain (`hanc`); see "Ancestry" below.

**Build.** The image builds `cargo build --release` with overflow checks on
(`CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true`, as in the proof profile), for linux/amd64. The proofs
are at the Aeneas level: rustc compiling this Rust is trusted, as for the rest of the repository
(README, trusted base). The ARM64 binary-level results (lean-isa) are about the `proof` profile on
aarch64 and do not cover this image.

## Behaviour

* **Handshake.** `PeerInfo` reply: fuzz version 1, JAM version 0.8.1, app `jam-rs-verified` 0.1.0,
  and features = the fuzzer's ∧ (ancestry | fork). It never sets a bit the fuzzer did not offer;
  `feature-refine` (2^2, jam-fuzzing PR 214) is not supported.
* **One fresh session per connection.** The binary binds `JAM_FUZZ_SOCK_PATH` itself (no socat)
  and runs each connection in its own thread with its own state (CI runs two sessions in sequence
  against one container). A second `Initialize` in a session closes the connection.
* **Initialize.** The key-values are decoded to `State` (failure closes the connection: the state
  cannot be represented), re-serialized (a difference is logged; the returned root is then the
  re-serialized state's, so the fuzzer sees it at once), and the reply is `state_root(σ)`. The
  header's hash names the state.
* **ImportBlock.** A block that does not decode closes the connection (a malformed message, as the
  protocol requires and as jam-lean does). A block whose parent hash is not a held state gets
  `Error`. Otherwise `import_block` runs on the parent's state and retained headers; a rejection is
  `Error("block import failure: <stage> error")`, an import is `StateRoot(state_root(σ′))`, and σ′ is
  held under the block's header hash. The fuzzer does not read the error text.
* **Forks.** Up to 32 states are held, most recent first, each with its own retained headers, so
  a block may build on any held state (the fuzzer's forks have depth 1 and always continue from the
  original block). A state is kept as its key-values and decoded again for each child: the Rust
  `State` is kept Aeneas-friendly (no `Clone`), and `import_block` consumes it.
* **Ancestry.** 𝐀 (GP §11.4.1) is the headers imported in the session, starting from the
  `Initialize` header, keeping the last 𝖫. `Initialize`'s ancestry items are (slot, hash) pairs, not
  headers, and eq. 11.38 needs a header's parent and prior state root, so they cannot stand in for
  headers: a report anchored before the `Initialize` header fails the anchor check. jam-lean's
  target does the same. The protocol says the check should be skipped when `feature-ancestry` is
  off; the target cannot skip it without changing the proved import, so it does not (Adam,
  2026-12-09: left as is).
  In the GP 0.8.1 campaign (jam-fuzzing branch `0.8.1-campaign`, `fuzz` spec) the fuzzer negotiates
  no ancestry: it offers features 0x2 (forks only) and sends an empty ancestry list, and each trace
  starts with `Initialize` part-way along a chain. Replayed locally after the `fuzz`-spec update
  (PR 235), 8 of the 13 campaign traces reject a block the trace imports, at the GP anchor check:
  each has a report whose lookup anchor is older than the `Initialize` header (1796655877_4021,
  1796667316_2387, 1796669070_3210, 1796668954_2631, 1796670637_2934, 1796725955_2559,
  1796729100_9104, 1796815084_2574). The other 5 pass, and no state root differed. Full ancestry
  headers from the fuzzer, i.e. the last 𝖫 headers before the `Initialize` header, would resolve it.
* **GetState.** The held key-values for that header hash; an unknown hash closes the connection.
* **Specs.** `JAM_FUZZ_SPEC` = `tiny`, `fuzz` or `full`, with the parameters of fuzz-proto's
  "Protocol Parameters" table (`src/params.rs`). `tiny` is jam-lean's `Params.tiny` with
  𝖦_A = 10,000,000 and 𝖦_I = 50,000,000, as the table and the v0.8.1 trace vectors use. `fuzz` is
  the shrunk spec of jam-fuzzing PR 237 (1b85472), the fuzzer's default from GP 0.8.1: 17 cores,
  epochs of 30 slots (Y = 25), R = 5, K = 4, D = 32, L = 24, 𝖦_T = 800,000,000,
  𝖦_R = 5,875,000,000, 𝖦_A and 𝖦_I full's, 51 genesis validators. The ring domain is computed by
  `import_block` from 3𝖢 validators (512 for `fuzz`, within the embedded SRS).
* **Panics.** None are expected (the proved code is panic-free under its hypotheses). A panic in
  the glue, or an overflow check, ends that session's thread and closes its connection; the server
  keeps listening.

## Tests

* `cargo test -p jam-rs-target`: the handshake's feature intersection, the README's encodings,
  framing, and every case that must close the session (`tests/protocol.rs`).
* `JAM_FUZZ_EXAMPLES=…/fuzz-proto/examples/0.8.1 cargo test --release -p jam-rs-target -- --ignored`:
  jam-fuzzing's recorded 0.8.1 sessions replayed in-process (also `jam-rs-target session DIR…`).
* `.github/workflows/target.yml` (pull requests touching the target, pushes to `main`): builds the
  image, runs it the way jam-fuzzing runs Docker targets (`--user uid:gid`, `--init`, the
  `JAM_FUZZ*` variables, the socket in the mounted data directory) and drives jam-fuzzing's
  official 0.8.1 sessions (`forks` and `no_forks`, at 1b85472, recorded on the `fuzz` spec, so the
  container runs with `JAM_FUZZ_SPEC=fuzz`) through the socket with jam-fuzzing's `minifuzz
  --spec fuzz` (jam-types-py v0.8.1, fea2be3), both sessions against one container.
  `scripts/minifuzz-check.sh` fails unless every request got its recorded response (minifuzz
  itself exits 0 after a mismatch). It also checks the image refuses to start without the
  variables.
* The v0.8.1 trace vectors go through the same `import_block` in the jam-vectors harness
  (`crates/jam-vectors/tests/traces.rs`, 1000/1000 blocks); CI fetches them at `af66762` (`scripts/fetch-traces.sh`) and replays them
  on every push and pull request.

Speed. In CI (the image on GitHub's ubuntu-latest amd64 runner, through the socket) both
official sessions together (204 requests, about 200 blocks) take about 19 s, roughly 0.1 s per block,
against 0.2–0.3 s per block for jam-lean's target. On an Apple M-series laptop (native, release,
in-process) the same sessions take about 49 s, between 3 ms and 2.8 s per block. Where the time goes
has not been profiled.

## Running

```
cargo build --release -p jam-rs-target
crates/jam-rs-target/scripts/fetch-jam-fuzzing.sh /tmp/jam-fuzzing
target/release/jam-rs-target session /tmp/jam-fuzzing/fuzz-proto/examples/0.8.1/forks --spec fuzz
JAM_FUZZ=1 JAM_FUZZ_SPEC=fuzz JAM_FUZZ_DATA_PATH=/tmp/jam_fuzz \
  JAM_FUZZ_SOCK_PATH=/tmp/jam_fuzz/fuzz.sock target/release/jam-rs-target
```

The image:

```
docker pull ghcr.io/ascrivener/jam-rs-verified:latest
docker run --rm --init --user "$(id -u):$(id -g)" -v /tmp/jam_fuzz:/tmp/jam_fuzz \
  -e JAM_FUZZ=1 -e JAM_FUZZ_SPEC=fuzz -e JAM_FUZZ_DATA_PATH=/tmp/jam_fuzz \
  -e JAM_FUZZ_SOCK_PATH=/tmp/jam_fuzz/fuzz.sock ghcr.io/ascrivener/jam-rs-verified:latest
```

Build it locally with `docker build -f crates/jam-rs-target/Dockerfile .` from the repository root.
It is published from `main` as `latest` and the short commit SHA (`target.yml`).

## Open items

* jam-fuzzing's `targets.json`: listing the image there is Adam's decision; nothing has been
  opened on jam-fuzzing.
* `feature-refine` (RefineBundle) is not supported: refine is off-chain and not part of the proved
  import.
* The trace harness and `src/kv.rs` each have a copy of the key-value decoder; the harness could use
  this crate's.
