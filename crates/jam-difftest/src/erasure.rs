//! Differential cases for `jam_erasure` (GP Appendix H). Each line is checked by
//! `lean/DiffTest/JamErasure.lean`.
//!
//! Formats: numbers in decimal; a list is comma-separated (`-` if empty); a list of lists is
//! `;`-separated lists (`-` if there are none, `.` for an empty inner list); octet strings in hex
//! (`-` if empty); `none` for `None`.

use std::io::{self, Write};

use crate::{hex, Lcg};

fn nums<T: ToString>(xs: &[T]) -> String {
    if xs.is_empty() {
        return "-".to_string();
    }
    xs.iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn rows(m: &[Vec<u16>]) -> String {
    if m.is_empty() {
        return "-".to_string();
    }
    m.iter()
        .map(|r| {
            if r.is_empty() {
                ".".to_string()
            } else {
                nums(r)
            }
        })
        .collect::<Vec<_>>()
        .join(";")
}

fn chunks_out(c: &Option<Vec<Vec<u8>>>) -> String {
    match c {
        None => "none".to_string(),
        Some(cs) if cs.is_empty() => "-".to_string(),
        Some(cs) => cs
            .iter()
            .map(|x| {
                if x.is_empty() {
                    ".".to_string()
                } else {
                    hex(x)
                }
            })
            .collect::<Vec<_>>()
            .join(";"),
    }
}

/// Chunks with indices: `hex:idx` items, `;`-separated (`.` for empty octets), `-` if none.
fn chunks_in(c: &[(Vec<u8>, usize)]) -> String {
    if c.is_empty() {
        return "-".to_string();
    }
    c.iter()
        .map(|(x, j)| {
            format!(
                "{}:{j}",
                if x.is_empty() {
                    ".".to_string()
                } else {
                    hex(x)
                }
            )
        })
        .collect::<Vec<_>>()
        .join(";")
}

fn word(rng: &mut Lcg) -> u16 {
    match rng.next() % 8 {
        0 => 0,
        1 => 1,
        2 => u16::MAX,
        _ => rng.next() as u16,
    }
}

/// An index: small, near 2^16 (where `toField` wraps) or anywhere in `usize`.
fn index(rng: &mut Lcg) -> usize {
    match rng.next() % 4 {
        0 | 1 => (rng.next() % 20) as usize,
        2 => 65530 + (rng.next() % 12) as usize,
        _ => rng.spread() as usize,
    }
}

fn bytes(rng: &mut Lcg, len: usize) -> Vec<u8> {
    (0..len).map(|_| rng.next() as u8).collect()
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    use jam_erasure::*;
    for a in [0u16, 1, 2, 0x8000, u16::MAX] {
        for b in [0u16, 1, 2, 0x8000, u16::MAX] {
            writeln!(w, "gf_mul {a} {b} {}", gf_mul(a, b))?;
        }
    }
    for _ in 0..n {
        let (a, b) = (word(rng), word(rng));
        writeln!(w, "gf_add {a} {b} {}", gf_add(a, b))?;
        writeln!(w, "gf_mul {a} {b} {}", gf_mul(a, b))?;
    }
    for _ in 0..n / 4 {
        let a = word(rng);
        writeln!(w, "gf_inv {a} {}", gf_inv(a))?;
        writeln!(w, "to_field {a} {}", to_field(a))?;
        writeln!(w, "of_field {a} {}", of_field(a))?;
    }
    // shard counts, d' and g(j)
    for v in 0..1100 {
        writeln!(w, "original_shards {v} {}", original_shards(v))?;
    }
    for d in 0..600 {
        writeln!(w, "padded_shards {d} {}", padded_shards(d))?;
    }
    for _ in 0..n / 10 {
        let d = (rng.next() % 400) as usize;
        let j = (rng.next() % 1100) as usize;
        writeln!(w, "code_index {d} {j} {}", code_index(d, j))?;
    }
    // Lagrange weights: up to 8 source and target indices, with repeats among the sources and
    // targets that hit source points
    for _ in 0..n / 50 {
        let src: Vec<usize> = (0..rng.next() % 9).map(|_| index(rng)).collect();
        let tgt: Vec<usize> = (0..rng.next() % 9)
            .map(|_| {
                if !src.is_empty() && rng.next() % 3 == 0 {
                    src[(rng.next() as usize) % src.len()]
                } else {
                    index(rng)
                }
            })
            .collect();
        writeln!(
            w,
            "lagrange {} {} {}",
            nums(&src),
            nums(&tgt),
            rows(&lagrange(&src, &tgt))
        )?;
    }
    // interpolation with ragged rows and words shorter or longer than the rows
    for _ in 0..n / 50 {
        let m: Vec<Vec<u16>> = (0..rng.next() % 6)
            .map(|_| (0..rng.next() % 6).map(|_| word(rng)).collect())
            .collect();
        let ws: Vec<u16> = (0..rng.next() % 7).map(|_| word(rng)).collect();
        writeln!(
            w,
            "interpolate {} {} {}",
            rows(&m),
            nums(&ws),
            nums(&interpolate(&m, &ws))
        )?;
    }
    // ℰ_C for v ≤ 12 on data of any length up to 3 · 2d (so many are rejected); ℛ on subsets of
    // its output, and on chunks that break one check each
    for _ in 0..n / 200 {
        let v = (rng.next() % 13) as usize;
        let d = original_shards(v);
        let len = match rng.next() % 3 {
            0 => (rng.next() % 30) as usize,
            _ => 2 * d * (rng.next() % 4) as usize,
        };
        let data = bytes(rng, len);
        let enc = encode(v, &data);
        writeln!(w, "encode {v} {} {}", hex(&data), chunks_out(&enc))?;
        if let Some(cs) = enc {
            let mut idx: Vec<usize> = (0..v).collect();
            for i in (1..idx.len()).rev() {
                idx.swap(i, (rng.next() as usize) % (i + 1));
            }
            let mut c: Vec<(Vec<u8>, usize)> =
                idx.iter().take(d).map(|&j| (cs[j].clone(), j)).collect();
            match rng.next() % 6 {
                0 if !c.is_empty() => {
                    c.pop();
                }
                1 if c.len() > 1 => {
                    c[1].1 = c[0].1;
                }
                2 if !c.is_empty() => {
                    c[0].1 = v + (rng.next() % 3) as usize;
                }
                3 if !c.is_empty() => {
                    c[0].0.push(0);
                }
                _ => {}
            }
            let r = recover(v, &c);
            writeln!(
                w,
                "recover {v} {} {}",
                chunks_in(&c),
                r.map_or("none".to_string(), |x| if x.is_empty() {
                    ".".to_string()
                } else {
                    hex(&x)
                })
            )?;
        }
    }
    Ok(())
}
