import Generated.JamBlock.Funs
import Refines.JamCodec
import Refines.JamHash.Blake2b
import Bridge.JamCollections
import Spec.BlockEncode
import Spec.ByteArray

/-! # jam-block: the hashes a block commits to (`crates/jam-block/src/encode.rs`)

* `header_hash_spec`: the Rust `header_hash` returns, without panicking, jam-lean's
  `JAM.Header.hash` of the bridged header, for any `Blake2b256` instance satisfying
  `Bridge.HashRefines`.
* `header_hash_blake2b`: the same for the proved `jam_hash::Blake2b`, with no hash hypothesis. -/

open Aeneas Aeneas.Std Result Bridge Bridge.JamCollections

namespace Refines.JamBlock

/-- **$\mathcal{H}(\mathcal{E}(\mathbf{H}))$.** For a Blake2b-256 instance satisfying `HashRefines`, and a
    header whose encoding fits in a `usize` (`hfit`, a physical bound), `header_hash` returns,
    without panicking, the 32 octets of jam-lean's `JAM.Header.hash (header h)`. -/
theorem header_hash_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (h : jam_codec.Header) (hfit : (header h).encode.length ≤ Usize.max) :
    jam_block.encode.header_hash inst h ⦃ r => octets32 r = JAM.Header.hash (header h) ⦄ := by
  unfold jam_block.encode.header_hash
  have he := Refines.JamCodec.header_encode_refines h (alloc.vec.Vec.new U8) (by simpa using hfit)
  step with he as ⟨out, hout⟩
  obtain ⟨r, hr, hro⟩ := hH (alloc.vec.Vec.deref out)
  simp only [hr, WP.spec_ok]
  rw [Spec.BlockEncode.header_hash_eq]
  have hin : byteArr (alloc.vec.Vec.deref out).val = ⟨(header h).encode.toArray⟩ := by
    have : bytes out = (header h).encode := by simpa [bytes] using hout
    simp only [byteArr, alloc.vec.Vec.deref, Slice.from_val]
    rw [← this]; rfl
  rw [hin] at hro
  rw [← hro, Spec.toList_eq_data]
  simp [octets32, byteArr]

/-- `header_hash_spec` at the proved `jam_hash::Blake2b`: no hash hypothesis left. -/
theorem header_hash_blake2b (h : jam_codec.Header) (hfit : (header h).encode.length ≤ Usize.max) :
    jam_block.encode.header_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 h ⦃ r =>
      octets32 r = JAM.Header.hash (header h) ⦄ :=
  header_hash_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines h hfit

end Refines.JamBlock
