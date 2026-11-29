//! Differential cases for `jam_crypto_field` (𝔽_r and 𝔽_q in Montgomery form). Each line is checked
//! by `lean/DiffTest/JamCryptoField.lean`, which runs the generated Lean on the same octets.

use std::io::{self, Write};

use crate::{hex, Lcg};
use jam_crypto_field::{fq, fr};

/// Octets of an integer below 2^(8n), biased towards the boundaries (0, 1, p − 1, p, all ones).
fn sample(rng: &mut Lcg, n: usize, p_le: &[u8]) -> Vec<u8> {
    let mut v: Vec<u8> = (0..n).map(|_| rng.next() as u8).collect();
    match rng.next() % 8 {
        0 => v.iter_mut().for_each(|b| *b = 0),
        1 => {
            v.iter_mut().for_each(|b| *b = 0);
            v[0] = 1;
        }
        2 => v.copy_from_slice(p_le),
        3 => {
            v.copy_from_slice(p_le);
            v[0] = v[0].wrapping_sub(1);
        }
        4 => v.iter_mut().for_each(|b| *b = 0xff),
        // below p: clear the top bits of the most significant octet
        _ => v[n - 1] &= p_le[n - 1] >> 1,
    }
    v
}

macro_rules! field_cases {
    ($name:ident, $tag:expr, $f:ident, $modulus:expr, $n:expr) => {
        /// `<tag> <a> <b> <a valid?> ...`: for canonical `a`, `b`, the octets of a + b, a − b,
        /// a · b, a⁻¹, a² and −a; for a non-canonical input, `-` (rejected by `from_le_checked`).
        fn $name(w: &mut impl Write, rng: &mut Lcg, count: usize) -> io::Result<()> {
            let mut p = [0u8; $n];
            jam_crypto_field::mont::limbs_to_le(&$modulus.p, &mut p, 0);
            for _ in 0..count {
                let a = sample(rng, $n, &p);
                let b = sample(rng, $n, &p);
                match ($f::from_le_checked(&a, 0), $f::from_le_checked(&b, 0)) {
                    (Some(x), Some(y)) => writeln!(
                        w,
                        "{} {} {} {} {} {} {} {} {}",
                        $tag,
                        hex(&a),
                        hex(&b),
                        hex(&$f::to_le(&$f::add(&x, &y))),
                        hex(&$f::to_le(&$f::sub(&x, &y))),
                        hex(&$f::to_le(&$f::mul(&x, &y))),
                        hex(&$f::to_le(&$f::inv(&x))),
                        hex(&$f::to_le(&$f::sq(&x))),
                        hex(&$f::to_le(&$f::neg(&x)))
                    )?,
                    _ => writeln!(w, "{}_reject {} {}", $tag, hex(&a), hex(&b))?,
                }
            }
            Ok(())
        }
    };
}

field_cases!(fr_cases, "fr_ops", fr, fr::FR, 32);
field_cases!(fq_cases, "fq_ops", fq, fq::FQ, 48);

/// `fr_sqrt <a> <root or ->`: Tonelli–Shanks on canonical `a`.
fn sqrt_cases(w: &mut impl Write, rng: &mut Lcg, count: usize) -> io::Result<()> {
    let mut p = [0u8; 32];
    jam_crypto_field::mont::limbs_to_le(&fr::FR.p, &mut p, 0);
    for _ in 0..count {
        let a = sample(rng, 32, &p);
        if let Some(x) = fr::from_le_checked(&a, 0) {
            // squares half of the time
            let x = if rng.next() % 2 == 0 { fr::sq(&x) } else { x };
            let enc = fr::to_le(&x);
            match fr::sqrt(&x) {
                Some(r) => writeln!(w, "fr_sqrt {} {}", hex(&enc), hex(&fr::to_le(&r)))?,
                None => writeln!(w, "fr_sqrt {} -", hex(&enc))?,
            }
        }
    }
    Ok(())
}

/// All field cases. Inversion and square roots run a few hundred Montgomery products each, so
/// the budget is small: the generated Lean is interpreted on the Lean side.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let k = (n / 1000).clamp(4, 40);
    fr_cases(w, rng, k)?;
    fq_cases(w, rng, k)?;
    sqrt_cases(w, rng, k)?;
    Ok(())
}
