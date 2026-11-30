#!/usr/bin/env bash
# Compile the workspace crates for aarch64 under the binary-proof spike's proof profile and write
# one object file per crate to $OUT (default: lean-isa/BinarySpike/obj, not committed).
#
# The profile (docs/spike-binary.md, "Proof profile"), defined in one place for everything that
# builds the proved code (this script, CI's regeneration check, the Benchmarks workflow):
#   rustc        : the pinned nightly in tools/aeneas-pin (RUST_NIGHTLY)
#   target       : aarch64-unknown-linux-gnu
#   `[profile.proof]` in Cargo.toml: opt-level 2, codegen-units 1, panic = abort, overflow-checks
#                  on, debug-assertions off
#   tools/proof-rustflags: no auto-vectorisation; no cross-crate inlining of small `pub fn`s
# Extra rustc flags can be passed in $EXTRA (e.g. EXTRA="-C target-feature=-neon,-fp-armv8").
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
source "$ROOT/tools/aeneas-pin"
source "$ROOT/tools/proof-rustflags"
OUT="${OUT:-$ROOT/lean-isa/BinarySpike/obj}"
TD="${CARGO_TARGET_DIR:-$OUT/target}"
mkdir -p "$OUT"
FLAGS="$PROOF_RUSTFLAGS ${EXTRA:-}"
for crate in "$@"; do
  rm -rf "$TD/aarch64-unknown-linux-gnu/proof/build/$crate" "$TD/aarch64-unknown-linux-gnu/proof/deps/${crate//-/_}"-*.o
  RUSTFLAGS="$FLAGS" CARGO_TARGET_DIR="$TD" cargo "+$RUST_NIGHTLY" rustc -q --locked --profile proof \
    -p "$crate" --lib --target aarch64-unknown-linux-gnu -- --emit=obj
  obj=$( (ls -t "$TD"/aarch64-unknown-linux-gnu/proof/build/"$crate"/*/out/*.o \
    "$TD"/aarch64-unknown-linux-gnu/proof/deps/"${crate//-/_}"-*.o 2>/dev/null || true) | head -1)
  [[ -n "$obj" ]] || { echo "no object for $crate" >&2; exit 1; }
  cp "$obj" "$OUT/$crate.o"
  echo "$OUT/$crate.o"
done
rustc "+$RUST_NIGHTLY" --version > "$OUT/rustc-version.txt"
echo "$FLAGS" > "$OUT/rustflags.txt"
