import Refines.JamSafrole.Main
import Refines.JamRing
import Refines.JamHash.Sha512
import Refines.JamHash.Shake
import Spec.Instances

/-! # The proved Bandersnatch instances of Safrole's VRF traits (`crates/jam-safrole/src/instances.rs`)

`Vrf<H>` (the Thin VRF) and `Ring<H, K>` (the ring VRF over a parsed SRS) against the Bandersnatch
fields of jam-lean's closed model `JAM.crypto s`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamSafrole

open jam_safrole Bridge Bridge.JamSafrole Spec.Instances

theorem alist_eq_abytes {n : Usize} (a : Std.Array U8 n) : alist a = abytes a := by
  simp [alist, ablob, abytes, Spec.toList_eq_data]

theorem bytes_eq_sbytes (v : alloc.vec.Vec U8) : bytes v = sbytes (alloc.vec.Vec.deref v) := by
  simp [bytes, sbytes, Refines.JamBandersnatch.deref_val]

/-- The Thin VRF instance. -/
abbrev vrfInst {H : Type} (ih : jam_hash.Sha512 H) : BsVrf (instances.Vrf H) :=
  instances.Vrf.Insts.Jam_safroleBsVrf ih

/-- The ring VRF instance. -/
abbrev ringInst {H K : Type} (ih : jam_hash.Sha512 H) (ik : jam_hash.Shake128 K) :
    BsRing (instances.Ring H K) :=
  instances.Ring.Insts.Jam_safroleBsRing ih ik

theorem vrf_verify_spec {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) (k x m sg : Slice U8) (hx : x.length + 300 ≤ Usize.max)
    (hm : m.length + 300 ≤ Usize.max) :
    (vrfInst ih).bs_verify k x m sg ⦃ b =>
      b = (JAM.crypto s).bsVerify (sbytes k) (sbytes x) (sbytes m) (sbytes sg) ⦄ := by
  rw [crypto_bsVerify]
  exact Refines.JamBandersnatch.verify_spec hH k x m sg (by omega) (by omega)

theorem vrf_output_spec {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) (sg : Slice U8) :
    (vrfInst ih).bs_output sg ⦃ o => alist o = (JAM.crypto s).bsOut (sbytes sg) ⦄ := by
  rw [crypto_bsOut]
  apply WP.spec_mono (Refines.JamBandersnatch.output_spec hH sg)
  intro o ho; rw [alist_eq_abytes]; exact ho

theorem ring_root_inst_spec {H K : Type} (ih : jam_hash.Sha512 H) (ik : jam_hash.Shake128 K)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (h : H) (k : K)
    (ks : Slice (Std.Array U8 32#usize)) :
    (ringInst ih ik).ring_root ⟨S, h, k⟩ ks ⦃ r => bytes r = (JAM.crypto s).bsRingRoot (ks.val.map alist) ⦄ := by
  rw [crypto_bsRingRoot]
  have e : ks.val.map alist = ks.val.map abytes := by
    apply List.map_congr_left; intro a _; exact alist_eq_abytes a
  rw [e]
  apply WP.spec_mono (Refines.JamRing.ring_root_spec S s hS ks)
  intro r hr; rw [bytes_eq_sbytes]; exact hr

theorem ring_verify_inst_spec {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (h : H) (k : K)
    (r x m p : Slice U8) (hx : x.length + 300 ≤ Usize.max) (hm : m.length + 300 ≤ Usize.max) :
    (ringInst ih ik).ring_verify ⟨S, h, k⟩ r x m p ⦃ b =>
      b = (JAM.crypto s).bsRingVerify (sbytes r) (sbytes x) (sbytes m) (sbytes p) ⦄ := by
  rw [crypto_bsRingVerify]
  exact Refines.JamRing.ring_verify_spec hH hK hS r x m p (by omega) hm

theorem ring_output_inst_spec {H K : Type} {ih : jam_hash.Sha512 H} (ik : jam_hash.Shake128 K)
    (hH : Sha512Refines ih.sha512) (s : JamCrypto.Ring.Srs) (R : instances.Ring H K) (p : Slice U8) :
    (ringInst ih ik).ring_output R p ⦃ o => alist o = (JAM.crypto s).bsRingOut (sbytes p) ⦄ := by
  rw [crypto_bsRingOut]
  apply WP.spec_mono (Refines.JamBandersnatch.output_spec hH p)
  intro o ho; rw [alist_eq_abytes]; exact ho

/-! ## The instances refine the closed model -/

/-- **The Thin VRF instance refines `JAM.crypto s`**: `Vrf<H>`'s `bs_verify` and `bs_output` are
the closed model's `bsVerify` (`Thin.verify … .vectors`) and `bsOut` (`Thin.vrfOutput`), given that
the SHA-512 parameter computes jam-lean's. -/
theorem vrf_refines {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) : BsVrfRefines (vrfInst ih) (JAM.crypto s) :=
  ⟨fun k x m sg hx hm => vrf_verify_spec hH s k x m sg hx hm, fun sg => vrf_output_spec hH s sg⟩

/-- **The ring VRF instance refines `JAM.crypto s`**: `Ring<H, K>` over an SRS `S` representing
jam-lean's `s` has `ring_root`, `ring_verify` and `ring_output` equal to the closed model's
`bsRingRoot`, `bsRingVerify` and `bsRingOut` (GP v0.8.1, domain 2048, `Reading.vectors`), given that
the SHA-512 and SHAKE128 parameters compute jam-lean's. `SrsRepr` holds for every SRS that
`srs::parse` returns (`Refines.JamRing.srs_parse_spec`). -/
theorem ring_refines {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (h : H) (k : K) :
    BsRingRefines (ringInst ih ik) ⟨S, h, k⟩ (JAM.crypto s) :=
  ⟨fun ks => ring_root_inst_spec ih ik hS h k ks,
   fun r x m p hx hm => ring_verify_inst_spec hH hK hS h k r x m p hx hm,
   fun p => ring_output_inst_spec ik hH s ⟨S, h, k⟩ p⟩

/-- **Safrole with the proved instances**: with jam-hash's proved Blake2b and the proved ring VRF
over a parsed SRS, the Rust Safrole transition is jam-lean's `JAM.safrole params (JAM.crypto s)`. -/
theorem safrole_real {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (h : H) (k : K)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst ih) (ringInst ih ik) ⟨S, h, k⟩ p st i ⦃ r =>
      result r = JAM.safrole params (JAM.crypto s) (state st) (input i) ⦄ :=
  safrole_blake2b _ _ (JAM.crypto s) _ (ring_refines hH hK hS h k) params p hp st i

/-- **The seal check with the proved Thin VRF**: `seal_valid` is jam-lean's
`JAM.sealValid params (JAM.crypto s)`. -/
theorem seal_valid_real {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) (params : JAM.Params) (p : Params) (hp : params.epochLen = p.epoch_len.val)
    (sk : SealKeys) (eta3 author : Std.Array U8 32#usize) (slot : U32) (unsigned : Slice U8)
    (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header) (hs : hd.slot = slot.val)
    (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst ih) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.crypto s) (sealKeys sk) (alist eta3) (alist author) hd ⦄ :=
  seal_valid_spec _ (JAM.crypto s) (vrf_refines hH s) params p hp sk eta3 author slot unsigned seal_sig vrf_sig
    hd hs hu hss hvs hlen

/-- The hash hypotheses are satisfiable: `safrole_real` with the model SHA-512 and SHAKE128
(jam-lean's own functions), for every parsed SRS. -/
theorem safrole_real_model {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst Bridge.sha512Inst)
      (ringInst Bridge.sha512Inst Bridge.shake128Inst) ⟨S, (), ()⟩ p st i ⦃ r =>
      result r = JAM.safrole params (JAM.crypto s) (state st) (input i) ⦄ :=
  safrole_real Bridge.sha512Refines_model Bridge.shake128Refines_model hS () () params p hp st i

/-- `seal_valid_real` with the model SHA-512. -/
theorem seal_valid_real_model (s : JamCrypto.Ring.Srs) (params : JAM.Params) (p : Params)
    (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys) (eta3 author : Std.Array U8 32#usize)
    (slot : U32) (unsigned : Slice U8) (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header)
    (hs : hd.slot = slot.val) (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst Bridge.sha512Inst) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.crypto s) (sealKeys sk) (alist eta3) (alist author) hd ⦄ :=
  seal_valid_real Bridge.sha512Refines_model s params p hp sk eta3 author slot unsigned seal_sig vrf_sig
    hd hs hu hss hvs hlen

/-! ## With jam-hash's proved hashes: no hash hypothesis

`Refines.JamHash.Sha512.sha512_sha512Refines` and `Refines.JamHash.Shake.shake_shake128Refines`
discharge `Sha512Refines` and `Shake128Refines` for the proved `jam_hash::Sha512Impl` and
`jam_hash::Shake`. -/

/-- The proved SHA-512 instance. -/
abbrev sha512Proved := jam_hash.sha512.Sha512Impl.Insts.Jam_hashSha512
/-- The proved SHAKE128 instance. -/
abbrev shake128Proved := jam_hash.shake.Shake.Insts.Jam_hashShake128

/-- `vrf_refines` for `Vrf<Sha512Impl>`: no hypothesis. -/
theorem vrf_refines_proved (s : JamCrypto.Ring.Srs) : BsVrfRefines (vrfInst sha512Proved) (JAM.crypto s) :=
  vrf_refines Refines.JamHash.Sha512.sha512_sha512Refines s

/-- `ring_refines` for `Ring<Sha512Impl, Shake>`: the only hypothesis is `SrsRepr` (which holds for
every SRS that `srs::parse` returns, `Refines.JamRing.srs_parse_spec`). -/
theorem ring_refines_proved {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (h : jam_hash.sha512.Sha512Impl) (k : jam_hash.shake.Shake) :
    BsRingRefines (ringInst sha512Proved shake128Proved) ⟨S, h, k⟩ (JAM.crypto s) :=
  ring_refines Refines.JamHash.Sha512.sha512_sha512Refines Refines.JamHash.Shake.shake_shake128Refines hS h k

/-- **Safrole with every instance proved**: jam-hash's Blake2b, and the Thin and ring VRFs over
jam-hash's SHA-512 and SHAKE128, over a parsed SRS. The Rust Safrole transition is jam-lean's
`JAM.safrole params (JAM.crypto s)`; the hypotheses are `SrsRepr` and `ParamsAgree`. -/
theorem safrole_proved {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (h : jam_hash.sha512.Sha512Impl) (k : jam_hash.shake.Shake)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst sha512Proved)
      (ringInst sha512Proved shake128Proved) ⟨S, h, k⟩ p st i ⦃ r =>
      result r = JAM.safrole params (JAM.crypto s) (state st) (input i) ⦄ :=
  safrole_real Refines.JamHash.Sha512.sha512_sha512Refines Refines.JamHash.Shake.shake_shake128Refines
    hS h k params p hp st i

/-- **The seal check with the proved Thin VRF and SHA-512**: `seal_valid` is jam-lean's
`JAM.sealValid params (JAM.crypto s)`, with no hash hypothesis. -/
theorem seal_valid_proved (s : JamCrypto.Ring.Srs) (params : JAM.Params) (p : Params)
    (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys) (eta3 author : Std.Array U8 32#usize)
    (slot : U32) (unsigned : Slice U8) (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header)
    (hs : hd.slot = slot.val) (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst sha512Proved) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.crypto s) (sealKeys sk) (alist eta3) (alist author) hd ⦄ :=
  seal_valid_real Refines.JamHash.Sha512.sha512_sha512Refines s params p hp sk eta3 author slot unsigned
    seal_sig vrf_sig hd hs hu hss hvs hlen

end Refines.JamSafrole
