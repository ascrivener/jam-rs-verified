//! A reader over octets for the JAM codec (GP Appendix C), for the glue's own decoders (the fuzzer
//! messages and the state's key-values). Blocks and headers are decoded by the proved
//! `jam_codec` decoders, not here.

use jam_codec::Hash;
use jam_collections::SortedSet;

pub type Res<T> = Result<T, String>;

pub struct R<'a> {
    pub b: &'a [u8],
    pub p: usize,
}

impl<'a> R<'a> {
    pub fn new(b: &'a [u8]) -> R<'a> {
        R { b, p: 0 }
    }
    pub fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        if n > self.b.len() - self.p {
            return Err(format!("truncated at {} (+{n})", self.p));
        }
        let s = &self.b[self.p..self.p + n];
        self.p += n;
        Ok(s)
    }
    pub fn arr<const N: usize>(&mut self) -> Res<[u8; N]> {
        let mut a = [0u8; N];
        a.copy_from_slice(self.take(N)?);
        Ok(a)
    }
    pub fn hash(&mut self) -> Res<Hash> {
        self.arr::<32>()
    }
    pub fn u8(&mut self) -> Res<u8> {
        Ok(self.take(1)?[0])
    }
    /// $\mathcal{E}_n$: an n-octet little-endian integer (n ≤ 8).
    pub fn fixed(&mut self, n: usize) -> Res<u64> {
        let s = self.take(n)?;
        let mut v = 0u64;
        for i in (0..n).rev() {
            v = (v << 8) | s[i] as u64;
        }
        Ok(v)
    }
    /// $\mathcal{E}$ of a natural (the variable-length encoding).
    pub fn nat(&mut self) -> Res<u64> {
        match jam_codec::decode_nat(self.b, self.p) {
            None => Err(format!("bad natural at {}", self.p)),
            Some((v, q)) => {
                self.p = q;
                Ok(v)
            }
        }
    }
    /// A length prefix, rejected when it is longer than what is left (so no allocation is sized
    /// by an untrusted length beyond the input).
    pub fn len(&mut self) -> Res<usize> {
        let n = self.nat()?;
        if n > (self.b.len() - self.p) as u64 {
            return Err(format!("length {n} beyond input at {}", self.p));
        }
        Ok(n as usize)
    }
    pub fn var(&mut self) -> Res<Vec<u8>> {
        let n = self.len()?;
        Ok(self.take(n)?.to_vec())
    }
    pub fn seq<T>(&mut self, n: usize, mut f: impl FnMut(&mut R<'a>) -> Res<T>) -> Res<Vec<T>> {
        let mut v = Vec::new();
        for _ in 0..n {
            v.push(f(self)?);
        }
        Ok(v)
    }
    pub fn var_seq<T>(&mut self, f: impl FnMut(&mut R<'a>) -> Res<T>) -> Res<Vec<T>> {
        let n = self.len()?;
        self.seq(n, f)
    }
    pub fn opt<T>(&mut self, f: impl FnOnce(&mut R<'a>) -> Res<T>) -> Res<Option<T>> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(f(self)?)),
            d => Err(format!("bad option discriminator {d}")),
        }
    }
    pub fn bool(&mut self) -> Res<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            d => Err(format!("bad bool {d}")),
        }
    }
    pub fn hash_set(&mut self) -> Res<jam_codec::HashSet> {
        let v = self.var_seq(|r| r.hash())?;
        jam_codec::HashSet::from_sorted(v).ok_or_else(|| "hash set not strictly ascending".to_string())
    }
    pub fn sorted_hashes(&mut self) -> Res<SortedSet<Hash>> {
        let v = self.var_seq(|r| r.hash())?;
        SortedSet::from_sorted(v).ok_or_else(|| "set not strictly ascending".to_string())
    }
    pub fn rest(&self) -> &'a [u8] {
        &self.b[self.p..]
    }
    pub fn end(&self) -> Res<()> {
        if self.p == self.b.len() {
            Ok(())
        } else {
            Err(format!("{} trailing octets", self.b.len() - self.p))
        }
    }
}
