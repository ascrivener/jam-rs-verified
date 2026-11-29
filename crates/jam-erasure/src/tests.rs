use super::*;

/// Carry-less product reduced modulo the field polynomial, written independently of `gf_mul`.
fn mul_ref(a: u16, b: u16) -> u16 {
    let mut p: u32 = 0;
    for i in 0..16 {
        if (b >> i) & 1 == 1 {
            p ^= (a as u32) << i;
        }
    }
    for i in (16..32).rev() {
        if (p >> i) & 1 == 1 {
            p ^= POLY << (i - 16);
        }
    }
    p as u16
}

#[test]
fn mul_matches_reference() {
    let mut x: u64 = 7;
    for _ in 0..20_000 {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let (a, b) = ((x >> 16) as u16, (x >> 40) as u16);
        assert_eq!(gf_mul(a, b), mul_ref(a, b));
    }
}

#[test]
fn inverse() {
    assert_eq!(gf_inv(0), 1);
    for a in 1..=u16::MAX {
        assert_eq!(gf_mul(a, gf_inv(a)), 1, "a = {a}");
    }
}

#[test]
fn cantor_bijection() {
    for m in 0..=u16::MAX {
        assert_eq!(of_field(to_field(m)), m);
    }
}

#[test]
fn shards_and_indices() {
    assert_eq!(original_shards(6), 3);
    assert_eq!(original_shards(1023), 342);
    assert_eq!(padded_shards(1), 1);
    assert_eq!(padded_shards(2), 2);
    assert_eq!(padded_shards(3), 4);
    assert_eq!(padded_shards(342), 512);
    let g: Vec<usize> = (0..6).map(|j| code_index(3, j)).collect();
    assert_eq!(g, vec![0, 1, 2, 4, 5, 6]);
}

#[test]
fn recover_inverts_encode_tiny() {
    let v = 6;
    let data: Vec<u8> = (0..24u32).map(|i| (i * 37 + 5) as u8).collect();
    let chunks = encode(v, &data).unwrap();
    assert_eq!(chunks.len(), v);
    // systematic: the first d chunks hold the data
    for subset in [[0usize, 1, 2], [3, 4, 5], [5, 1, 3], [2, 4, 0]] {
        let c: Vec<(Vec<u8>, usize)> = subset.iter().map(|&j| (chunks[j].clone(), j)).collect();
        assert_eq!(recover(v, &c), Some(data.clone()), "{subset:?}");
    }
}

#[test]
fn encode_rejects() {
    // length not a multiple of 2d (d = 3 for v = 6)
    assert_eq!(encode(6, &[0u8; 5]), None);
    // d = 0 reached only through encode_with
    assert_eq!(encode_with(0, &[], &[]), None);
}

#[test]
fn recover_rejects_each_check() {
    let v = 6;
    let data = vec![1u8; 12];
    let ch = encode(v, &data).unwrap();
    let ok: Vec<(Vec<u8>, usize)> =
        vec![(ch[0].clone(), 0), (ch[3].clone(), 3), (ch[5].clone(), 5)];
    assert!(recover(v, &ok).is_some());
    // empty
    assert_eq!(recover(v, &[]), None);
    // wrong count
    assert_eq!(recover(v, &ok[..2]), None);
    // duplicate index
    let mut dup = ok.clone();
    dup[1].1 = 0;
    assert_eq!(recover(v, &dup), None);
    // index ≥ v
    let mut big = ok.clone();
    big[2].1 = 6;
    assert_eq!(recover(v, &big), None);
    // unequal lengths
    let mut uneq = ok.clone();
    uneq[1].0.truncate(2);
    assert_eq!(recover(v, &uneq), None);
    // odd length (all equal)
    let odd: Vec<(Vec<u8>, usize)> = ok.iter().map(|(x, j)| (x[..3].to_vec(), *j)).collect();
    assert_eq!(recover(v, &odd), None);
}
