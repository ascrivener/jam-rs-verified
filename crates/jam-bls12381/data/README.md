# Data

* `bls12-381-srs-2-11-uncompressed-zcash.bin` (590320 octets, sha256
  `1d7d27e4f5f3c6190989bea58803180d3e19f725a57069392a405ac78b233c7d`): the KZG SRS of the
  Bandersnatch ring VRF, [τⁱ]G1 for i < 6145 and [τⁱ]G2 for i < 2 (Zcash powers-of-τ ceremony).
  Copied byte for byte from jam-lean at the pinned commit (`lean/lakefile.lean`),
  `JamCryptoTest/data/` (see the README there for its origin), which took it from ark-vrf 0.1.0
  (`https://github.com/davxy/ark-vrf`, commit `bf2d1cf8ec648cf57b0eb1252639798481e05a29`,
  `data/srs/`). CI checks the hash and the bytes against that upstream file
  (`scripts/check-srs.sh`). Format: a little-endian u64 count of
  G1 points, the G1 points (96-octet uncompressed zcash encoding), a u64 count of G2 points, the
  G2 points (192 octets each), as jam-lean's `JamCrypto.Ring.Srs.parse` reads it.
