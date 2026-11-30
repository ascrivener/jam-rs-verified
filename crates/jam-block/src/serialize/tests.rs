use super::*;

#[test]
fn keys_layout() {
    assert_eq!(key_of_index(7).0[..2], [7, 0]);
    let k = key_of_service(255, 0x0403_0201);
    assert_eq!(k.0[..9], [255, 1, 0, 2, 0, 3, 0, 4, 0]);
    let mut a = [0u8; 27];
    for (i, b) in a.iter_mut().enumerate() {
        *b = 100 + i as u8;
    }
    let k = key_of_service_hash(0x0403_0201, &Key27(a));
    assert_eq!(k.0[..10], [1, 100, 2, 101, 3, 102, 4, 103, 104, 105]);
    assert_eq!(k.0[30], 126);
}

#[test]
fn simple_components() {
    let mut out = Vec::new();
    encode_auth_pools(&[vec![[1; 32]], vec![]], &mut out);
    assert_eq!(out.len(), 1 + 32 + 1);
    assert_eq!(out[0], 1);
    let mut out = Vec::new();
    encode_last_acc_out(&[(5, [2; 32])], &mut out);
    assert_eq!(out[..5], [1, 5, 0, 0, 0]);
    assert_eq!(out.len(), 1 + 4 + 32);
    let mut out = Vec::new();
    encode_avail(&[None, None], &mut out);
    assert_eq!(out, vec![0, 0]);
}
