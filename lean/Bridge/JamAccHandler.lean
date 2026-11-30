import Bridge.JamAccumulate
import Bridge.JamWork
import Bridge.JamCodec
import Generated.JamAccumulate.Funs

/-! # The accumulate handler's environment

* `envOf`: the Rust `handler::AccEnv` as jam-lean's `JAM.AccEnv`, field by field;
* `EnvInv`: the encoded inputs fit `usize` (the bound `host_fetch_spec` needs, `hin`). -/

open Aeneas Aeneas.Std

namespace Bridge.Acc

open jam_accumulate Bridge.JamCollections

/-- The invocation's environment, field by field. -/
def envOf (e : handler.AccEnv) : JAM.AccEnv where
  params := Bridge.Work.paramsOf e.params
  slot := e.slot.val
  entropy := octets32 e.entropy
  inputs := e.inputs.val.map Bridge.Work.inputOf
  code := Bridge.vblob e.code

theorem envOf_injective : Function.Injective envOf := by
  intro a b h
  cases a; cases b
  simp only [envOf, JAM.AccEnv.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 := Bridge.Work.paramsOf_injective h1
  have e2 : _ := UScalar.eq_of_val_eq h2
  have e3 := octets32_injective h3
  have e4' := (List.map_injective_iff.mpr Bridge.Work.inputOf_injective) h4
  have e4 := alloc.vec.Vec.ext _ _ e4'
  have e5 := Bridge.vblob_injective h5
  subst e1 e2 e3 e4 e5
  rfl

/-- The encoded inputs fit `usize`. -/
def EnvInv (e : handler.AccEnv) : Prop :=
  (JAM.Codec.varSeq JAM.AccumulateInput.encode (e.inputs.val.map Bridge.Work.inputOf)).length ≤ Usize.max

end Bridge.Acc
