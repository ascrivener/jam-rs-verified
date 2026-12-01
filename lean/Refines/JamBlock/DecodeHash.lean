import Refines.JamBlock.Encode
import Refines.JamCodec.DecodeExtrinsic

/-! # The extrinsic hash of a decoded extrinsic

`Refines.JamBlock.extrinsic_hash_blake2b` has two hypotheses about the extrinsic: `ExtrinsicSorted` and
`hfit`. For an extrinsic the Rust decoder accepts, both follow from decoding
(`Refines.JamCodec.decode_extrinsic_spec`, `decode_extrinsic_hfit`), given the physical bound that the
input is at most `usize::MAX / 9` octets. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock

open jam_codec Bridge Bridge.JamCollections

/-- For an extrinsic `decode_extrinsic` accepts from at most `usize::MAX / 9` octets, `extrinsic_hash` with
the proved Blake2b returns, without panicking, jam-lean's `JAM.Extrinsic.hash` of the bridged extrinsic:
no hypothesis on the extrinsic is left. -/
theorem decode_extrinsic_hash_blake2b (p : JAM.Params) (bs : Slice U8) (c : Usize)
    (hp : p.coreCount = c.val) (hcap : 9 * bs.val.length ≤ Usize.max) (x : Extrinsic)
    (hd : decode_extrinsic bs c = ok (some x)) :
    jam_block.encode.extrinsic_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 x ⦃ r =>
      octets32 r = JAM.Extrinsic.hash (extrinsic x) ⦄ := by
  have hs : ExtrinsicSorted x := by
    have h := Refines.JamCodec.decode_extrinsic_spec p bs c hp
    rw [hd, WP.spec_ok] at h
    exact h.2 x rfl
  exact extrinsic_hash_blake2b x hs (Refines.JamCodec.decode_extrinsic_hfit p bs c hp hcap x hd)

end Refines.JamBlock
