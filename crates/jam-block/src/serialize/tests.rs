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
    put_seq(&[vec![[1; 32]], vec![]], &mut out);
    assert_eq!(out.len(), 1 + 32 + 1);
    assert_eq!(out[0], 1);
    let mut out = Vec::new();
    encode_auth_queue(&[vec![[1; 32], [2; 32]], vec![[3; 32]]], &mut out);
    assert_eq!(out.len(), 3 * 32);
    assert_eq!((out[0], out[32], out[64]), (1, 2, 3));
    let mut out = Vec::new();
    put_var_seq(&[(5u32, [2u8; 32])], &mut out);
    assert_eq!(out[..5], [1, 5, 0, 0, 0]);
    assert_eq!(out.len(), 1 + 4 + 32);
    let mut out = Vec::new();
    put_seq::<Option<AvailAssignment>>(&[None, None], &mut out);
    assert_eq!(out, vec![0, 0]);
    let mut out = Vec::new();
    put_var_seq(&[[9u8; 336]], &mut out);
    assert_eq!(out.len(), 1 + 336);
    let set = HashSet::from_sorted(vec![[1; 32], [2; 32]]).unwrap();
    let mut out = Vec::new();
    encode_hash_set(&set, &mut out);
    assert_eq!((out.len(), out[0], out[1], out[33]), (65, 2, 1, 2));
}

#[test]
fn privileges_layout() {
    let mut z: SortedMap<u32, u64> = SortedMap::empty();
    z.insert(7, 0x0102);
    let mut out = Vec::new();
    encode_privileges(1, &[2, 3], 4, 5, &z, &mut out);
    assert_eq!(out[..20], [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0]);
    assert_eq!(out[20..], [1, 7, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0]);
}
