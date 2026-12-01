#!/usr/bin/env bash
# Fetch the GP v0.8.1 block-import traces (jam-test-vectors `traces/`) into vendor/jam-traces-v081,
# pinned by commit: jam-conformance/jam-test-vectors PR #117, head af66762. Used by
# crates/jam-vectors/tests/traces.rs (set JAM_TRACES_V081 to the printed directory).
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-test-vectors.git
COMMIT=af667627ba4bb26baf214d1ac049ba4d202ba2c8
DEST="$(cd "$(dirname "$0")/.." && pwd)/vendor/jam-traces-v081"
if [ ! -d "$DEST/.git" ]; then
  git init --quiet "$DEST"
  git -C "$DEST" remote add origin "$REPO"
  git -C "$DEST" sparse-checkout set traces
fi
git -C "$DEST" fetch --quiet --depth 1 --filter=blob:none origin "$COMMIT"
git -C "$DEST" -c advice.detachedHead=false checkout --quiet FETCH_HEAD
[ "$(git -C "$DEST" rev-parse HEAD)" = "$COMMIT" ] || { echo "traces not at $COMMIT" >&2; exit 1; }
echo "$DEST/traces"
