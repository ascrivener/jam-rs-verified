#!/usr/bin/env bash
# Fetch jam-conformance/jam-fuzzing's fuzz-proto/ (the protocol, minifuzz and the official GP v0.8.1
# fuzzer sessions, recorded on the `fuzz` spec) at the pinned commit (jam-fuzzing PR 237), into DEST (default
# crates/jam-rs-target/vendor/jam-fuzzing). A shallow, sparse fetch: the repository's fuzz-reports/
# is gigabytes.
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-fuzzing
COMMIT=1b8547290a39233b0869bbe2c083a09b3c669f8c   # [fuzz-proto] Shrink the fuzz spec (#237)
DEST="${1:-$(dirname "$0")/../vendor/jam-fuzzing}"
if [ "$(git -C "$DEST" rev-parse HEAD 2>/dev/null || true)" != "$COMMIT" ]; then
  rm -rf "$DEST"
  mkdir -p "$DEST"
  git -C "$DEST" init --quiet
  git -C "$DEST" remote add origin "$REPO"
  git -C "$DEST" sparse-checkout set fuzz-proto
  git -C "$DEST" fetch --quiet --depth 1 --filter=blob:none origin "$COMMIT"
  git -C "$DEST" -c advice.detachedHead=false checkout --quiet FETCH_HEAD
fi
echo "jam-fuzzing at $(git -C "$DEST" rev-parse HEAD)"
