import Refines.JamEd25519.Scalar
import Bridge.Sha512
import Bridge.EdVerify
import Refines.JamHash.Sha512

/-! # Ed25519 verification (`crates/jam-ed25519/src/lib.rs`)

`verify_spec`: for any SHA-512 instance satisfying `Bridge.Sha512Refines`, the Rust `verify`
returns, without panicking, jam-lean's `JamCrypto.Ed25519.verify` (ZIP 215) of the same octets.
`verify_model` applies it to the model instance (jam-lean's own SHA-512), so the hypothesis is
satisfiable and the theorem non-vacuous. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamEd25519

open jam_ed25519 Refines.JamCryptoField Bridge
open JamCrypto (Point)
open JamCrypto.Ed25519 (curve)

theorem push_range_loop_spec (v : alloc.vec.Vec U8) (s : Slice U8) (off n i : Usize)
    (hs : off.val + n.val ≤ s.length) (hi : i.val ≤ n.val)
    (hv : v.val.length + (n.val - i.val) ≤ Usize.max) :
    push_range_loop v s off n i ⦃ r =>
      r.val = v.val ++ (s.val.drop (off.val + i.val)).take (n.val - i.val) ⦄ := by
  unfold push_range_loop
  split
  · have hin : i.val < n.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    step as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    step with push_range_loop_spec v1 s off n i3 hs (by scalar_tac)
      (by rw [hv1]; simp; scalar_tac) as ⟨r, hr⟩
    rw [hr, hv1, List.append_assoc]
    congr 1
    have hk : n.val - i.val = (n.val - i3.val) + 1 := by scalar_tac
    have hlt : off.val + i.val < s.val.length := by scalar_tac
    rw [hk, List.drop_eq_getElem_cons (i := off.val + i.val) (by simpa using hlt), List.take_succ_cons, List.singleton_append]
    congr 2
    · rw [hx]; simp [hi1]
    · congr 1; scalar_tac
  · have : n.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- $R \frown A \frown m$. -/
@[step] theorem challenge_input_spec (key msg sig : Slice U8) (hk : key.length = 32)
    (hs : sig.length = 64) (hmsg : msg.length + 64 ≤ Usize.max) :
    challenge_input key msg sig ⦃ v => v.val = sig.val.take 32 ++ key.val ++ msg.val ⦄ := by
  unfold challenge_input push_range
  step with push_range_loop_spec (alloc.vec.Vec.new U8) sig 0#usize 32#usize 0#usize
    (by simp; scalar_tac) (by simp) (by simp; scalar_tac) as ⟨v, hv⟩
  simp only [alloc.vec.Vec.new] at hv
  step with push_range_loop_spec v key 0#usize (Slice.len key) 0#usize (by simp) (by simp)
    (by rw [hv]; simp; scalar_tac) as ⟨v1, hv1⟩
  step with push_range_loop_spec v1 msg 0#usize (Slice.len msg) 0#usize (by simp) (by simp)
    (by rw [hv1, hv]; simp; scalar_tac) as ⟨v2, hv2⟩
  rw [hv2, hv1, hv]
  simp [List.take_of_length_le]

theorem sbytes_take (s : Slice U8) (n : Nat) : (sbytes s).take n = (s.val.take n).map fun b => UInt8.ofNat b.val := by
  simp [sbytes, List.map_take]

theorem sbytes_drop (s : Slice U8) (n : Nat) : (sbytes s).drop n = (s.val.drop n).map fun b => UInt8.ofNat b.val := by
  simp [sbytes, List.map_drop]

theorem eight_val : limbsVal scalar.EIGHT.val = 8 := by
  unfold scalar.EIGHT; simp [limbsVal, Std.Array.make]

/-- **Ed25519 verification** (ZIP 215): the Rust `verify` returns, without panicking, jam-lean's
    `JamCrypto.Ed25519.verify` of the same octets, for any SHA-512 instance that computes jam-lean's
    `JAM.Sha512.hash`, and any message with `msg.length + 64 ≤ Usize.max` (the challenge input
    $R \frown A \frown m$ is built in a `Vec`). -/
@[step] theorem verify_spec {H : Type} (inst : jam_hash.Sha512 H) (hH : Sha512Refines inst.sha512)
    (key msg sig : Slice U8) (hmsg : msg.length + 64 ≤ Usize.max) :
    jam_ed25519.verify inst key msg sig ⦃ b =>
      b = JamCrypto.Ed25519.verify (sbytes key) (sbytes msg) (sbytes sig) ⦄ := by
  unfold jam_ed25519.verify
  rw [Spec.Ed25519.verify_eq]
  have hkl : (sbytes key).length = key.length := by simp
  have hsl : (sbytes sig).length = sig.length := by simp
  by_cases hk : key.length = 32
  · have hk' : (Slice.len key != 32#usize) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simp [hk]
    simp only [hk', Bool.false_eq_true, ↓reduceIte]
    by_cases hs : sig.length = 64
    · have hs' : (Slice.len sig != 64#usize) = false := by
        simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simp [hs]
      have hlen : ((sbytes key).length != 32 || (sbytes sig).length != 64) = false := by
        simp [hk, hs]
      simp only [hs', Bool.false_eq_true, ↓reduceIte, hlen]
      step with from_le_at_spec sig 32#usize (by simp; scalar_tac) as ⟨sv, hsv⟩
      step with is_reduced_spec sv as ⟨b, hb⟩
      have hS : JamCrypto.Modular.leToNat ((sbytes sig).drop 32) = limbsVal sv.val := by
        rw [hsv, sbytes_drop, leToNat_map, List.take_of_length_le (by simp; scalar_tac)]
      rw [hS]
      by_cases hSL : limbsVal sv.val < JamCrypto.Ed25519.L
      · have hge : ¬ (limbsVal sv.val ≥ JamCrypto.Ed25519.L) := by omega
        simp only [hb, hSL, decide_true, ↓reduceIte, hge]
        step with decode_at_spec key 0#usize (by simp; scalar_tac) as ⟨oa, hoa⟩
        have hkey : ((sbytes key).drop 0).take 32 = sbytes key := by
          simp [List.take_of_length_le, hk]
        rw [hkey] at hoa
        generalize JamCrypto.Ed25519.decode JamCrypto.Ed25519.zip215 (sbytes key) = da at hoa ⊢
        cases oa <;> cases da <;> simp only [OptPt] at hoa
        · simp
        · rename_i A pA
          step with decode_at_spec sig 0#usize (by simp; scalar_tac) as ⟨orr, horr⟩
          rw [show ((sbytes sig).drop 0) = sbytes sig by simp] at horr
          generalize JamCrypto.Ed25519.decode JamCrypto.Ed25519.zip215 ((sbytes sig).take 32) = dr at horr ⊢
          cases orr <;> cases dr <;> simp only [OptPt] at horr
          · simp
          · rename_i R pR
            step with challenge_input_spec key msg sig hk hs hmsg as ⟨v, hv⟩
            obtain ⟨dg, hdg, hdgv⟩ := hH v.deref
            simp only [hdg]
            step with reduce_digest_spec dg as ⟨k, hkk⟩
            step with smul_spec sv B_repr as ⟨sb, hsb⟩
            step with smul_spec k hoa as ⟨ka, hka⟩
            step with sub_spec hsb horr as ⟨p1, hp1⟩
            step with sub_spec hp1 hka as ⟨d, hd⟩
            step with smul_spec scalar.EIGHT hd as ⟨p2, hp2⟩
            step with is_zero_spec hp2 as ⟨z, hz⟩
            have hdig : leU8 dg.val =
                JamCrypto.Modular.leToNat (JAM.Sha512.hash ((sbytes sig).take 32 ++ sbytes key ++ sbytes msg)) := by
              have hvd : sbytes v.deref = (sbytes sig).take 32 ++ sbytes key ++ sbytes msg := by
                simp [alloc.vec.Vec.deref, sbytes, hv, List.map_take]
              rw [← hvd, ← hdgv, abytes, leToNat_map]
            rw [hz, eight_val, hkk, hdig]
      · have hge : limbsVal sv.val ≥ JamCrypto.Ed25519.L := by omega
        simp only [hb, hSL, decide_false, Bool.false_eq_true, ↓reduceIte, hge, WP.spec_ok]
    · have hs' : (Slice.len sig != 64#usize) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; apply hs; have := congrArg UScalar.val h; simpa using this
      simp only [hs', ↓reduceIte, WP.spec_ok]
      simp [hs]
  · have hk' : (Slice.len key != 32#usize) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hk; have := congrArg UScalar.val h; simpa using this
    simp only [hk', ↓reduceIte, WP.spec_ok]
    simp [hk]

/-- The SHA-512 hypothesis of `verify_spec` is satisfiable: with `Bridge.sha512Inst` (jam-lean's
    own `JAM.Sha512.hash`) the Rust `verify` is jam-lean's `Ed25519.verify`, with no hypothesis
    on the hash. -/
theorem verify_model (key msg sig : Slice U8) (hmsg : msg.length + 64 ≤ Usize.max) :
    jam_ed25519.verify sha512Inst key msg sig ⦃ b =>
      b = JamCrypto.Ed25519.verify (sbytes key) (sbytes msg) (sbytes sig) ⦄ :=
  verify_spec sha512Inst sha512Refines_model key msg sig hmsg

/-- What jam-lean's closed model `JAM.crypto` uses as `edVerify` is what the Rust computes. -/
theorem verify_edVerify {H : Type} (inst : jam_hash.Sha512 H) (hH : Sha512Refines inst.sha512)
    (srs : JamCrypto.Ring.Srs) (key msg sig : Slice U8) (hmsg : msg.length + 64 ≤ Usize.max) :
    jam_ed25519.verify inst key msg sig ⦃ b =>
      b = (JAM.crypto srs).edVerify (sbytes key) (sbytes msg) (sbytes sig) ⦄ := by
  rw [Spec.Ed25519.crypto_edVerify]; exact verify_spec inst hH key msg sig hmsg

end Refines.JamEd25519

namespace Refines.JamEd25519

open jam_ed25519 Bridge

/-- **The `Zip215` instance of `EdVerify` satisfies `EdVerifyRefines`** for jam-lean's closed-model
    crypto `JAM.crypto srs` (any `srs`), given `Sha512Refines`. So the Ed25519 hypothesis of the
    state-transition theorems is discharged by a theorem, not only shown satisfiable. -/
theorem zip215_edVerifyRefines {H : Type} (inst : jam_hash.Sha512 H)
    (hH : Sha512Refines inst.sha512) (srs : JamCrypto.Ring.Srs) :
    EdVerifyRefines (Zip215.Insts.Jam_ed25519EdVerify inst).ed_verify (JAM.crypto srs) := by
  intro k m s hm
  simp only [Zip215.Insts.Jam_ed25519EdVerify, Zip215.Insts.Jam_ed25519EdVerify.ed_verify]
  exact verify_edVerify inst hH srs k m s hm

/-- With jam-lean's own SHA-512 (`Bridge.sha512Inst`), with no hypothesis at all. -/
theorem zip215_edVerifyRefines_model (srs : JamCrypto.Ring.Srs) :
    EdVerifyRefines (Zip215.Insts.Jam_ed25519EdVerify sha512Inst).ed_verify (JAM.crypto srs) :=
  zip215_edVerifyRefines sha512Inst sha512Refines_model srs

/-- With the proved SHA-512 (`jam_hash::Sha512Impl`), with no hypothesis at all: the SHA-512
    hypothesis is discharged by `Refines.JamHash.Sha512.sha512_sha512Refines`. -/
theorem zip215_edVerifyRefines_sha512 (srs : JamCrypto.Ring.Srs) :
    EdVerifyRefines
      (Zip215.Insts.Jam_ed25519EdVerify jam_hash.sha512.Sha512Impl.Insts.Jam_hashSha512).ed_verify
      (JAM.crypto srs) :=
  zip215_edVerifyRefines _ Refines.JamHash.Sha512.sha512_sha512Refines srs

end Refines.JamEd25519
