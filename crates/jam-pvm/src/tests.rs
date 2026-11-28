use super::*;

/// Paper formula for $\mathcal{X}_n$ over u128: $x + \lfloor x / 2^{8n-1} \rfloor (2^{64} - 2^{8n})$, with x reduced mod $2^{8n}$.
fn sext_ref(n: usize, x: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let w: u128 = 1u128 << (8 * n.min(16));
    let x = (x as u128) % w;
    let top = x >> (8 * n.min(16) - 1);
    let k = (1u128 << 64).saturating_sub(w);
    (x + top * k) as u64
}

#[test]
fn sext_examples() {
    assert_eq!(sext(0, 0xff), 0);
    assert_eq!(sext(1, 0x7f), 0x7f);
    assert_eq!(sext(1, 0x80), 0xffff_ffff_ffff_ff80);
    assert_eq!(sext(1, 0x1ff), u64::MAX);
    assert_eq!(sext(2, 0x8000), 0xffff_ffff_ffff_8000);
    assert_eq!(sext(4, 0x8000_0000), 0xffff_ffff_8000_0000);
    assert_eq!(sext(4, 0x7fff_ffff), 0x7fff_ffff);
    assert_eq!(sext(8, u64::MAX), u64::MAX);
    assert_eq!(sext(9, 0x1234), 0x1234);
}

#[test]
fn sext_matches_reference() {
    let mut x: u64 = 7;
    for _ in 0..20_000 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        for n in 0..=10 {
            assert_eq!(sext(n, x), sext_ref(n, x), "n={n} x={x:#x}");
        }
    }
}

#[test]
fn zeta_and_mask_padding() {
    let c = [1u8, 2, 3];
    assert_eq!(zeta(&c, 0, 0), 1);
    assert_eq!(zeta(&c, 1, 1), 3);
    assert_eq!(zeta(&c, 1, 2), 0);
    assert_eq!(zeta(&c, usize::MAX, usize::MAX), 0);
    let k = [true, false];
    assert!(mask_ext(&k, 0, 0));
    assert!(!mask_ext(&k, 0, 1));
    assert!(mask_ext(&k, 1, 1));
    assert!(mask_ext(&k, usize::MAX, 5));
}

#[test]
fn skip_examples() {
    let k = [true, false, false, true, true];
    assert_eq!(skip(&k, 0), 2);
    assert_eq!(skip(&k, 3), 0);
    assert_eq!(skip(&k, 4), 0); // past the end the mask reads 1
    let k = [false; 40];
    assert_eq!(skip(&k, 0), 24);
    assert_eq!(skip(&k, 20), 19);
}

#[test]
fn read_le_and_imm() {
    let c = [0xaa, 0x01, 0x02, 0x83];
    assert_eq!(read_le(&c, 0, 1, 3), 0x83_0201);
    assert_eq!(read_le(&c, 0, 1, 0), 0);
    assert_eq!(read_le(&c, 2, 1, 4), 0x83); // zero padding
    assert_eq!(imm_at(&c, 0, 1, 3), 0xffff_ffff_ff83_0201);
    assert_eq!(imm_at(&c, 0, 1, 2), 0x0201);
    let c = [0xffu8; 8];
    assert_eq!(read_le(&c, 0, 0, 8), u64::MAX);
}
