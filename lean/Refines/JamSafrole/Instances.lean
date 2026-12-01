import Refines.JamSafrole.Main
import Refines.JamRing
import Refines.JamHash.Sha512
import Refines.JamHash.Shake
import Spec.Instances

/-! # The proved Bandersnatch instances of Safrole's VRF traits (`crates/jam-safrole/src/instances.rs`)

`Vrf<H>` (the Thin VRF) and `Ring<H, K>` (the ring VRF over a parsed SRS) against the Bandersnatch
fields of jam-lean's closed model at any ring domain, `JAM.cryptoFor s dom` (the chain's domain is
`ringDomainOf`, `domainSize (3 · C)`); corollaries at `JAM.crypto s` (the domain 2048). -/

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
    (s : JamCrypto.Ring.Srs) (dom : Nat) (k x m sg : Slice U8) (hx : x.length + 300 ≤ Usize.max)
    (hm : m.length + 300 ≤ Usize.max) :
    (vrfInst ih).bs_verify k x m sg ⦃ b =>
      b = (JAM.cryptoFor s dom).bsVerify (sbytes k) (sbytes x) (sbytes m) (sbytes sg) ⦄ := by
  rw [cryptoFor_bsVerify]
  exact Refines.JamBandersnatch.verify_spec hH k x m sg (by omega) (by omega)

theorem vrf_output_spec {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) (dom : Nat) (sg : Slice U8) :
    (vrfInst ih).bs_output sg ⦃ o => alist o = (JAM.cryptoFor s dom).bsOut (sbytes sg) ⦄ := by
  rw [cryptoFor_bsOut]
  apply WP.spec_mono (Refines.JamBandersnatch.output_spec hH sg)
  intro o ho; rw [alist_eq_abytes]; exact ho

/-- The ring domain bound the instance needs: `257 ≤ dom ≤ 2^16`. -/
abbrev DomOK (dom : Usize) : Prop := 257 ≤ dom.val ∧ dom.val ≤ 2 ^ 16

theorem ring_root_inst_spec {H K : Type} (ih : jam_hash.Sha512 H) (ik : jam_hash.Shake128 K)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (dom : Usize)
    (hdom : DomOK dom) (h : H) (k : K) (ks : Slice (Std.Array U8 32#usize)) :
    (ringInst ih ik).ring_root ⟨S, dom, h, k⟩ ks ⦃ r =>
      bytes r = (JAM.cryptoFor s dom.val).bsRingRoot (ks.val.map alist) ⦄ := by
  rw [cryptoFor_bsRingRoot]
  have e : ks.val.map alist = ks.val.map abytes := by
    apply List.map_congr_left; intro a _; exact alist_eq_abytes a
  rw [e]
  show instances.Ring.Insts.Jam_safroleBsRing.ring_root ih ik ⟨S, dom, h, k⟩ ks ⦃ _ ⦄
  unfold instances.Ring.Insts.Jam_safroleBsRing.ring_root
  step with Refines.JamRing.keyset_size_spec dom hdom.1 as ⟨i, hi⟩
  step with Refines.JamRing.padding_spec as ⟨a, ha⟩
  step with Refines.JamRing.blinding_base_spec as ⟨a1, ha1⟩
  have hd := domainSize_keysetSize dom.val hdom.1
  have hl := le_nextPow2 dom.val
  have hu := nextPow2_le dom.val hdom.2
  have hk := Spec.Ring.keysetSize_eq dom.val
  have := Refines.JamRing.root_with_spec S s hS i (by rw [hi, hd]; omega) (by rw [hi, hd]; omega)
    (by rw [hi]; omega) ks a a1 (JamCrypto.Ring.Consts.v081 .vectors)
    (by rw [Spec.Ring.v081Vectors_eq]; exact ha) (by rw [Spec.Ring.v081Vectors_eq]; exact ha1)
  rw [hi] at this
  apply WP.spec_mono this
  intro r hr; rw [bytes_eq_sbytes]; exact hr

theorem ring_verify_inst_spec {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (dom : Usize)
    (hdom : DomOK dom) (h : H) (k : K)
    (r x m p : Slice U8) (hx : x.length + 300 ≤ Usize.max) (hm : m.length + 300 ≤ Usize.max) :
    (ringInst ih ik).ring_verify ⟨S, dom, h, k⟩ r x m p ⦃ b =>
      b = (JAM.cryptoFor s dom.val).bsRingVerify (sbytes r) (sbytes x) (sbytes m) (sbytes p) ⦄ := by
  rw [cryptoFor_bsRingVerify]
  show instances.Ring.Insts.Jam_safroleBsRing.ring_verify ih ik ⟨S, dom, h, k⟩ r x m p ⦃ _ ⦄
  unfold instances.Ring.Insts.Jam_safroleBsRing.ring_verify
  step with Refines.JamRing.keyset_size_spec dom hdom.1 as ⟨i, hi⟩
  have hk := Spec.Ring.keysetSize_eq dom.val
  rw [← hi]
  exact Refines.JamRing.verify081_spec hH hK hS i (by rw [hi]; omega) r x m p (by omega) hm

theorem ring_output_inst_spec {H K : Type} {ih : jam_hash.Sha512 H} (ik : jam_hash.Shake128 K)
    (hH : Sha512Refines ih.sha512) (s : JamCrypto.Ring.Srs) (dom : Nat) (R : instances.Ring H K) (p : Slice U8) :
    (ringInst ih ik).ring_output R p ⦃ o => alist o = (JAM.cryptoFor s dom).bsRingOut (sbytes p) ⦄ := by
  rw [cryptoFor_bsRingOut]
  apply WP.spec_mono (Refines.JamBandersnatch.output_spec hH p)
  intro o ho; rw [alist_eq_abytes]; exact ho

/-! ## The instances refine the closed model -/

/-- **The Thin VRF instance refines `JAM.cryptoFor s dom`** (any `dom`; the Thin VRF does not read
the ring domain): `Vrf<H>`'s `bs_verify` and `bs_output` are the closed model's `bsVerify`
(`Thin.verify … .vectors`) and `bsOut` (`Thin.vrfOutput`), given that the SHA-512 parameter computes
jam-lean's. -/
theorem vrf_refines {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) (dom : Nat) : BsVrfRefines (vrfInst ih) (JAM.cryptoFor s dom) :=
  ⟨fun k x m sg hx hm => vrf_verify_spec hH s dom k x m sg hx hm, fun sg => vrf_output_spec hH s dom sg⟩

/-- **The ring VRF instance refines `JAM.cryptoFor s dom`**: `Ring<H, K>` over an SRS `S`
representing jam-lean's `s`, with the ring domain `dom` in `[257, 2^16]` (`DomOK`), has `ring_root`,
`ring_verify` and `ring_output` equal to the closed model's `bsRingRoot`, `bsRingVerify` and
`bsRingOut` (GP v0.8.1, ring size `keysetSize dom`, `Reading.vectors`), given that the SHA-512 and
SHAKE128 parameters compute jam-lean's. `SrsRepr` holds for every SRS that `srs::parse` returns
(`Refines.JamRing.srs_parse_spec`); `DomOK` holds for the chain's domain `domainSize (3 · C)` when
`3 · C + 257 ≤ 2^16` (`Spec.Instances.domainSize_bounds`; tiny, fuzz and full by
`domainSize_bounds_tiny`, `_fuzz`, `_full`). -/
theorem ring_refines {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (dom : Usize)
    (hdom : DomOK dom) (h : H) (k : K) :
    BsRingRefines (ringInst ih ik) ⟨S, dom, h, k⟩ (JAM.cryptoFor s dom.val) :=
  ⟨fun ks => ring_root_inst_spec ih ik hS dom hdom h k ks,
   fun r x m p hx hm => ring_verify_inst_spec hH hK hS dom hdom h k r x m p hx hm,
   fun p => ring_output_inst_spec ik hH s dom.val ⟨S, dom, h, k⟩ p⟩

/-- **Safrole with the proved instances**: with jam-hash's proved Blake2b and the proved ring VRF
over a parsed SRS and the ring domain `dom`, the Rust Safrole transition is jam-lean's
`JAM.safrole params (JAM.cryptoFor s dom)`. -/
theorem safrole_real {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s) (dom : Usize)
    (hdom : DomOK dom) (h : H) (k : K)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst ih) (ringInst ih ik) ⟨S, dom, h, k⟩ p st i
      ⦃ r => result r = JAM.safrole params (JAM.cryptoFor s dom.val) (state st) (input i) ⦄ :=
  safrole_blake2b _ _ (JAM.cryptoFor s dom.val) _ (ring_refines hH hK hS dom hdom h k) params p hp st i

/-- **The seal check with the proved Thin VRF**: `seal_valid` is jam-lean's
`JAM.sealValid params (JAM.cryptoFor s dom)`, for any `dom`. -/
theorem seal_valid_real {H : Type} {ih : jam_hash.Sha512 H} (hH : Sha512Refines ih.sha512)
    (s : JamCrypto.Ring.Srs) (dom : Nat) (params : JAM.Params) (p : Params) (hp : params.epochLen = p.epoch_len.val)
    (sk : SealKeys) (eta3 author : Std.Array U8 32#usize) (slot : U32) (unsigned : Slice U8)
    (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header) (hs : hd.slot = slot.val)
    (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst ih) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.cryptoFor s dom) (sealKeys sk) (alist eta3) (alist author) hd ⦄ :=
  seal_valid_spec _ (JAM.cryptoFor s dom) (vrf_refines hH s dom) params p hp sk eta3 author slot unsigned
    seal_sig vrf_sig hd hs hu hss hvs hlen

/-- The hash hypotheses are satisfiable: `safrole_real` with the model SHA-512 and SHAKE128
(jam-lean's own functions), for every parsed SRS and every `DomOK` domain. -/
theorem safrole_real_model {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (dom : Usize) (hdom : DomOK dom)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst Bridge.sha512Inst)
      (ringInst Bridge.sha512Inst Bridge.shake128Inst) ⟨S, dom, (), ()⟩ p st i ⦃ r =>
      result r = JAM.safrole params (JAM.cryptoFor s dom.val) (state st) (input i) ⦄ :=
  safrole_real Bridge.sha512Refines_model Bridge.shake128Refines_model hS dom hdom () () params p hp st i

/-- `seal_valid_real` with the model SHA-512. -/
theorem seal_valid_real_model (s : JamCrypto.Ring.Srs) (dom : Nat) (params : JAM.Params) (p : Params)
    (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys) (eta3 author : Std.Array U8 32#usize)
    (slot : U32) (unsigned : Slice U8) (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header)
    (hs : hd.slot = slot.val) (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst Bridge.sha512Inst) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.cryptoFor s dom) (sealKeys sk) (alist eta3) (alist author) hd ⦄ :=
  seal_valid_real Bridge.sha512Refines_model s dom params p hp sk eta3 author slot unsigned seal_sig vrf_sig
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
theorem vrf_refines_proved (s : JamCrypto.Ring.Srs) (dom : Nat) :
    BsVrfRefines (vrfInst sha512Proved) (JAM.cryptoFor s dom) :=
  vrf_refines Refines.JamHash.Sha512.sha512_sha512Refines s dom

/-- `ring_refines` for `Ring<Sha512Impl, Shake>`: the hypotheses are `SrsRepr` (which holds for
every SRS that `srs::parse` returns, `Refines.JamRing.srs_parse_spec`) and `DomOK dom`. -/
theorem ring_refines_proved {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (dom : Usize) (hdom : DomOK dom) (h : jam_hash.sha512.Sha512Impl) (k : jam_hash.shake.Shake) :
    BsRingRefines (ringInst sha512Proved shake128Proved) ⟨S, dom, h, k⟩ (JAM.cryptoFor s dom.val) :=
  ring_refines Refines.JamHash.Sha512.sha512_sha512Refines Refines.JamHash.Shake.shake_shake128Refines hS
    dom hdom h k

/-- **Safrole with every instance proved**: jam-hash's Blake2b, and the Thin and ring VRFs over
jam-hash's SHA-512 and SHAKE128, over a parsed SRS and the ring domain `dom`. The Rust Safrole
transition is jam-lean's `JAM.safrole params (JAM.cryptoFor s dom)`; the hypotheses are `SrsRepr`,
`DomOK` and `ParamsAgree`. -/
theorem safrole_proved {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (dom : Usize) (hdom : DomOK dom) (h : jam_hash.sha512.Sha512Impl) (k : jam_hash.shake.Shake)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst sha512Proved)
      (ringInst sha512Proved shake128Proved) ⟨S, dom, h, k⟩ p st i ⦃ r =>
      result r = JAM.safrole params (JAM.cryptoFor s dom.val) (state st) (input i) ⦄ :=
  safrole_real Refines.JamHash.Sha512.sha512_sha512Refines Refines.JamHash.Shake.shake_shake128Refines
    hS dom hdom h k params p hp st i

/-- **The seal check with the proved Thin VRF and SHA-512**: `seal_valid` is jam-lean's
`JAM.sealValid params (JAM.cryptoFor s dom)`, with no hash hypothesis. -/
theorem seal_valid_proved (s : JamCrypto.Ring.Srs) (dom : Nat) (params : JAM.Params) (p : Params)
    (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys) (eta3 author : Std.Array U8 32#usize)
    (slot : U32) (unsigned : Slice U8) (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header)
    (hs : hd.slot = slot.val) (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst sha512Proved) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.cryptoFor s dom) (sealKeys sk) (alist eta3) (alist author) hd ⦄ :=
  seal_valid_real Refines.JamHash.Sha512.sha512_sha512Refines s dom params p hp sk eta3 author slot unsigned
    seal_sig vrf_sig hd hs hu hss hvs hlen

/-! ## At `JAM.crypto s`: the domain 2048 -/

theorem domOK_2048 : DomOK 2048#usize := by simp [DomOK]

/-- `ring_refines_proved` at `JAM.crypto s` (`dom = 2048`). -/
theorem ring_refines_crypto {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (h : jam_hash.sha512.Sha512Impl) (k : jam_hash.shake.Shake) :
    BsRingRefines (ringInst sha512Proved shake128Proved) ⟨S, 2048#usize, h, k⟩ (JAM.crypto s) := by
  rw [crypto_eq_cryptoFor_2048]
  exact ring_refines_proved hS 2048#usize domOK_2048 h k

/-- `vrf_refines_proved` at `JAM.crypto s`. -/
theorem vrf_refines_crypto (s : JamCrypto.Ring.Srs) : BsVrfRefines (vrfInst sha512Proved) (JAM.crypto s) := by
  rw [crypto_eq_cryptoFor_2048]
  exact vrf_refines_proved s 2048

/-- `safrole_proved` at `JAM.crypto s` (`dom = 2048`). -/
theorem safrole_proved_crypto {S : jam_ring.srs.Srs} {s : JamCrypto.Ring.Srs} (hS : Refines.JamRing.SrsRepr S s)
    (h : jam_hash.sha512.Sha512Impl) (k : jam_hash.shake.Shake)
    (params : JAM.Params) (p : Params) (hp : ParamsAgree params p) (st : SafroleState) (i : SafroleInput) :
    safrole jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 (vrfInst sha512Proved)
      (ringInst sha512Proved shake128Proved) ⟨S, 2048#usize, h, k⟩ p st i ⦃ r =>
      result r = JAM.safrole params (JAM.crypto s) (state st) (input i) ⦄ := by
  rw [crypto_eq_cryptoFor_2048]
  exact safrole_proved hS 2048#usize domOK_2048 h k params p hp st i

/-- `seal_valid_proved` at `JAM.crypto s`. -/
theorem seal_valid_proved_crypto (s : JamCrypto.Ring.Srs) (params : JAM.Params) (p : Params)
    (hp : params.epochLen = p.epoch_len.val) (sk : SealKeys) (eta3 author : Std.Array U8 32#usize)
    (slot : U32) (unsigned : Slice U8) (seal_sig vrf_sig : Std.Array U8 96#usize) (hd : JAM.Header)
    (hs : hd.slot = slot.val) (hu : hd.encodeUnsigned = sbytes unsigned) (hss : hd.sealSig = ablob seal_sig)
    (hvs : hd.vrfSig = ablob vrf_sig) (hlen : unsigned.val.length + 300 ≤ Usize.max) :
    seal_valid (vrfInst sha512Proved) p sk eta3 author slot unsigned seal_sig vrf_sig ⦃ b =>
      b = JAM.sealValid params (JAM.crypto s) (sealKeys sk) (alist eta3) (alist author) hd ⦄ := by
  rw [crypto_eq_cryptoFor_2048]
  exact seal_valid_proved s 2048 params p hp sk eta3 author slot unsigned seal_sig vrf_sig hd hs hu hss hvs hlen

end Refines.JamSafrole
