import JAM.Keccak

/-! # Characterisations of jam-lean's Keccak-256 (GP §3.8, $\mathcal{H}_K$)

Only its output length, for the Keccak parameter's model witness (`Bridge.keccakRefines_model`). -/

namespace Spec.Keccak

/-- $\mathcal{H}_K$ = Keccak-256 outputs 32 octets, on every input. -/
theorem keccak256_size (m : ByteArray) : (JAM.Keccak.keccak256 m).size = 32 := by
  simp [JAM.Keccak.keccak256, JAM.Keccak.sponge256, ByteArray.size]

end Spec.Keccak
