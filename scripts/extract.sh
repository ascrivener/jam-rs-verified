#!/usr/bin/env bash
# Regenerate lean/Generated from the Rust crates: Charon (Rust -> LLBC), then Aeneas (LLBC -> Lean).
#
#   scripts/extract.sh            regenerate every library crate under crates/ (see CRATES below)
#   scripts/extract.sh --install  first download the pinned Aeneas release into tools/bin
#                                 and install the pinned rustc nightly
#
# The pinned versions are in tools/aeneas-pin. charon and aeneas are taken from tools/bin if
# present, else from PATH; the versions they report must match the pins.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=../tools/aeneas-pin
source "$ROOT/tools/aeneas-pin"

# The crates to extract, found automatically: every library crate under crates/ (src/lib.rs)
# except test harnesses, which say so in their Cargo.toml (`[package.metadata.jam] harness = true`).
# A crate `jam-foo-bar` goes to lean/Generated/JamFooBar under the Aeneas namespace `jam_foo_bar`.
CRATES=()
for lib in "$ROOT"/crates/*/src/lib.rs; do
  dir="$(dirname "$(dirname "$lib")")"
  grep -qE '^harness *= *true' "$dir/Cargo.toml" && continue
  name="$(basename "$dir")"
  module="$(sed -E 's/(^|-)([a-z])/\U\2/g' <<<"$name")"
  CRATES+=("crates/$name:$module:${name//-/_}")
done
[[ ${#CRATES[@]} -gt 0 ]] || { echo "no crates found under crates/" >&2; exit 1; }

BIN="$ROOT/tools/bin"

if [[ "${1:-}" == "--install" ]]; then
  mkdir -p "$BIN"
  url="https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG/aeneas-linux-x86_64.tar.gz"
  echo "downloading $url"
  curl -sSLf "$url" | tar xz -C "$BIN" aeneas charon charon-driver rust-toolchain
  rustup toolchain install "$RUST_NIGHTLY" --profile minimal -c "$RUST_COMPONENTS"
fi

export PATH="$BIN:$PATH"

aeneas_version="$(aeneas -version)"
[[ "$aeneas_version" == *"$AENEAS_TAG"* ]] || {
  echo "aeneas reports '$aeneas_version', expected $AENEAS_TAG (tools/aeneas-pin)" >&2; exit 1; }
charon_version="$(charon version)"
[[ "$charon_version" == *"$CHARON_REV"* ]] || {
  echo "charon reports '$charon_version', expected $CHARON_REV (tools/aeneas-pin)" >&2; exit 1; }

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

for entry in "${CRATES[@]}"; do
  IFS=: read -r dir module ns <<<"$entry"
  llbc="$WORK/$ns.llbc"
  echo "== $dir"
  (cd "$ROOT/$dir" && RUSTUP_TOOLCHAIN="$RUST_NIGHTLY" charon cargo --preset=aeneas --dest-file "$llbc")
  rm -rf "$ROOT/lean/Generated/$module"
  aeneas -backend lean -loops-to-rec -split-files -no-progress-bar -abort-on-error \
    -namespace "$ns" -dest "$ROOT/lean" -subdir "Generated/$module" "$llbc"
done
