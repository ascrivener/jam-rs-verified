import Generated.JamStatistics.Funs
import Bridge.JamCodec
import JAM.Statistics

/-! # The statistics crate's types read as jam-lean's

Each record is read field by field, a `u64` as its value; a preimage pair as its service index
and octets. Nothing is computed. `Fits` says a jam-lean record's fields are all below $2^{64}$:
the refinement theorems say the Rust returns `None` exactly when jam-lean's result has a record
that does not fit. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- A validator record, field by field. -/
def vrec (r : jam_statistics.ValidatorRecord) : JAM.ValidatorRecord where
  blocks := r.blocks.val
  tickets := r.tickets.val
  preimages := r.preimages.val
  preimagesSize := r.preimages_size.val
  guarantees := r.guarantees.val
  assurances := r.assurances.val

/-- A core record, field by field. -/
def crec (r : jam_statistics.CoreRecord) : JAM.CoreRecord where
  daLoad := r.da_load.val
  popularity := r.popularity.val
  imports := r.imports.val
  xtCount := r.xt_count.val
  xtSize := r.xt_size.val
  exports := r.exports.val
  bundleLen := r.bundle_len.val
  gasUsed := r.gas_used.val

/-- A service record, field by field (jam-lean's pairs and triple from the corresponding fields). -/
def srec (r : jam_statistics.ServiceRecord) : JAM.ServiceRecord where
  provided := (r.provided_count.val, r.provided_size.val)
  refinement := (r.refinement_count.val, r.refinement_gas.val)
  imports := r.imports.val
  xtCount := r.xt_count.val
  xtSize := r.xt_size.val
  exports := r.exports.val
  accumulation := (r.acc_count.val, r.acc_transfers.val, r.acc_gas.val)

/-- Every field of a service record is below $2^{64}$. -/
def SFits (r : JAM.ServiceRecord) : Prop :=
  r.provided.1 < 2 ^ 64 ∧ r.provided.2 < 2 ^ 64 ∧ r.refinement.1 < 2 ^ 64 ∧
    r.refinement.2 < 2 ^ 64 ∧ r.imports < 2 ^ 64 ∧ r.xtCount < 2 ^ 64 ∧ r.xtSize < 2 ^ 64 ∧
    r.exports < 2 ^ 64 ∧ r.accumulation.1 < 2 ^ 64 ∧ r.accumulation.2.1 < 2 ^ 64 ∧
    r.accumulation.2.2 < 2 ^ 64

theorem srec_injective : Function.Injective srec := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ h
  simp only [srec, JAM.ServiceRecord.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8, ⟨h9, h10, h11⟩⟩ := h
  simp only [scalar_val_injective h1, scalar_val_injective h2, scalar_val_injective h3,
    scalar_val_injective h4, scalar_val_injective h5, scalar_val_injective h6,
    scalar_val_injective h7, scalar_val_injective h8, scalar_val_injective h9,
    scalar_val_injective h10, scalar_val_injective h11]

/-- A pair $(s, \mathbf{d})$ of $\mathbf{E}_P$. -/
def preimage (p : jam_statistics.Preimage) : Nat × List UInt8 := (p.requester.val, bytes p.blob)

/-- Every field of a validator record is below $2^{64}$. -/
def VFits (r : JAM.ValidatorRecord) : Prop :=
  r.blocks < 2 ^ 64 ∧ r.tickets < 2 ^ 64 ∧ r.preimages < 2 ^ 64 ∧ r.preimagesSize < 2 ^ 64 ∧
    r.guarantees < 2 ^ 64 ∧ r.assurances < 2 ^ 64

/-- Every field of a core record is below $2^{64}$. -/
def CFits (r : JAM.CoreRecord) : Prop :=
  r.daLoad < 2 ^ 64 ∧ r.popularity < 2 ^ 64 ∧ r.imports < 2 ^ 64 ∧ r.xtCount < 2 ^ 64 ∧
    r.xtSize < 2 ^ 64 ∧ r.exports < 2 ^ 64 ∧ r.bundleLen < 2 ^ 64 ∧ r.gasUsed < 2 ^ 64

theorem vrec_injective : Function.Injective vrec := by
  rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
  simp only [vrec, JAM.ValidatorRecord.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [scalar_val_injective h1, scalar_val_injective h2, scalar_val_injective h3,
    scalar_val_injective h4, scalar_val_injective h5, scalar_val_injective h6]

theorem crec_injective : Function.Injective crec := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ h
  simp only [crec, JAM.CoreRecord.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [scalar_val_injective h1, scalar_val_injective h2, scalar_val_injective h3,
    scalar_val_injective h4, scalar_val_injective h5, scalar_val_injective h6,
    scalar_val_injective h7, scalar_val_injective h8]

theorem preimage_injective : Function.Injective preimage := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [preimage, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [scalar_val_injective h1, bytes_injective h2]

/-- A bridged record always fits. -/
theorem vFits_vrec (r : jam_statistics.ValidatorRecord) : VFits (vrec r) := by
  simp only [VFits, vrec]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac

theorem cFits_crec (r : jam_statistics.CoreRecord) : CFits (crec r) := by
  simp only [CFits, crec]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac

end Bridge
