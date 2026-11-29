#!/usr/bin/env bash
# Compile the workspace crates for aarch64 under the binary-proof spike's proof profile and write
# one object file per crate to $OUT (default: lean-isa/BinarySpike/obj, not committed).
#
# The profile (docs/spike-binary.md, "Proof profile"):
#   rustc        : the pinned nightly in tools/aeneas-pin (RUST_NIGHTLY)
#   target       : aarch64-unknown-linux-gnu
#   opt-level    : 2   (cargo --release)
#   codegen-units: 1
#   panic        : abort
#   overflow-checks on, debug-assertions off
#   -C no-vectorize-loops -C no-vectorize-slp : no LLVM auto-vectorisation, so no NEON data
#     processing (Adam, 2026-11-29; `-C target-feature=-neon` is an ABI error on this target)
#   -Zcross-crate-inline-threshold=never : keeps small `pub fn`s as their own symbols in the rlib
#     (otherwise rustc marks them cross-crate-inlinable and emits no code for them in this crate).
# Extra rustc flags can be passed in $EXTRA (e.g. EXTRA="-C target-feature=-neon,-fp-armv8").
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
source "$ROOT/tools/aeneas-pin"
OUT="${OUT:-$ROOT/lean-isa/BinarySpike/obj}"
TD="${CARGO_TARGET_DIR:-$OUT/target}"
mkdir -p "$OUT"
FLAGS="-C codegen-units=1 -C panic=abort -C overflow-checks=on -C debug-assertions=off -C no-vectorize-loops -C no-vectorize-slp -Zcross-crate-inline-threshold=never ${EXTRA:-}"
for crate in "$@"; do
  rm -rf "$TD/aarch64-unknown-linux-gnu/release/build/$crate"
  RUSTFLAGS="$FLAGS" CARGO_TARGET_DIR="$TD" cargo "+$RUST_NIGHTLY" rustc -q --release -p "$crate" \
    --lib --target aarch64-unknown-linux-gnu -- --emit=obj
  obj=$(ls -t "$TD"/aarch64-unknown-linux-gnu/release/build/"$crate"/*/out/*.o | head -1)
  cp "$obj" "$OUT/$crate.o"
  echo "$OUT/$crate.o"
done
rustc "+$RUST_NIGHTLY" --version > "$OUT/rustc-version.txt"
echo "$FLAGS" > "$OUT/rustflags.txt"
