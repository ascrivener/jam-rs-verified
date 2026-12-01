#!/usr/bin/env bash
# Checks the ring VRF's SRS file against its upstream source (run by CI, job `rust`).
#
# The file is the KZG SRS that the tests, the difftest (and through it the crypto oracle) and the
# trace test load. The theorems take it as data (`hSrs`), so this check is what ties it to a
# published file. Upstream: ark-vrf (https://github.com/davxy/ark-vrf), the Bandersnatch VRF library
# published by davxy, who also publishes the Bandersnatch VRF spec (davxy/bandersnatch-vrf-spec) and the
# JAM test vectors (davxy/jam-test-vectors), at tag v0.1.0
# (commit bf2d1cf8ec648cf57b0eb1252639798481e05a29), path data/srs/bls12-381-srs-2-11-uncompressed-zcash.bin.
# The same bytes (git blob 2cb8c31e843de85af00629433da7e0cb4fd0f9ff) are at every ark-vrf tag
# from v0.1.0 through v0.7.0 (checked 2026-12-01). ark-vrf's src/testing.rs says the file is "Derived from
# <https://zfnd.org/conclusion-of-the-powers-of-tau-ceremony>"; that derivation is trusted, not
# checked here.
#
# Two checks, so neither the pinned hash nor the network alone decides:
#   1. the file's SHA-256 and git blob id equal the values below;
#   2. its bytes equal the upstream file fetched from GitHub at the pinned commit.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FILE="$ROOT/crates/jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin"
SHA256=1d7d27e4f5f3c6190989bea58803180d3e19f725a57069392a405ac78b233c7d
BLOB=2cb8c31e843de85af00629433da7e0cb4fd0f9ff
COMMIT=bf2d1cf8ec648cf57b0eb1252639798481e05a29
URL="https://raw.githubusercontent.com/davxy/ark-vrf/$COMMIT/data/srs/bls12-381-srs-2-11-uncompressed-zcash.bin"

if command -v sha256sum >/dev/null; then got=$(sha256sum "$FILE" | cut -d' ' -f1)
else got=$(shasum -a 256 "$FILE" | cut -d' ' -f1); fi
if [ "$got" != "$SHA256" ]; then
  echo "SRS sha256 is $got, expected $SHA256 (ark-vrf $COMMIT)" >&2; exit 1
fi
blob=$(git hash-object "$FILE")
if [ "$blob" != "$BLOB" ]; then
  echo "SRS git blob is $blob, expected $BLOB (ark-vrf $COMMIT)" >&2; exit 1
fi

tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
curl -sSfL --retry 3 -o "$tmp" "$URL"
if ! cmp -s "$FILE" "$tmp"; then
  echo "SRS differs from upstream $URL" >&2; exit 1
fi
echo "SRS ok: sha256 $SHA256, identical to ark-vrf $COMMIT data/srs/"
