#!/usr/bin/env bash
# Fetch the davxy JAM test vectors' codec, trie and STF (authorizations, disputes, safrole) suites into vendor/jam-test-vectors, pinned as in jam-lean
# (scripts/fetch-jam-vectors.sh there): tag v0.8.0 of davxy/jam-test-vectors. Used by
# crates/jam-vectors and crates/jam-trie (`cargo test`).
set -euo pipefail
REPO=https://github.com/davxy/jam-test-vectors.git
TAG=v0.8.0
DEST="$(cd "$(dirname "$0")/.." && pwd)/vendor/jam-test-vectors"
if [ ! -d "$DEST/.git" ]; then
  git -c advice.detachedHead=false clone --quiet --depth 1 --branch "$TAG" --filter=blob:none \
    --sparse "$REPO" "$DEST"
fi
git -C "$DEST" sparse-checkout set codec trie stf/authorizations stf/disputes stf/safrole
echo "jam-test-vectors at $(git -C "$DEST" describe --tags)"
