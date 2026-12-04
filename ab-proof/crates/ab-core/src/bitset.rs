/// Compact bitset representation over a universe `{0, ..., n-1}`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BitSet {
    words: Vec<u64>,
    n: usize,
}

impl BitSet {
    pub fn empty(n: usize) -> Self {
        let num_words = (n + 63) / 64;
        Self {
            words: vec![0u64; num_words],
            n,
        }
    }

    pub fn full(n: usize) -> Self {
        let num_words = (n + 63) / 64;
        let mut words = vec![u64::MAX; num_words];
        let rem = n % 64;
        if rem != 0 && num_words > 0 {
            words[num_words - 1] = (1u64 << rem) - 1;
        }
        Self { words, n }
    }

    pub fn from_ids(n: usize, ids: &[u32]) -> Self {
        let mut bs = Self::empty(n);
        for &id in ids {
            bs.insert(id as usize);
        }
        bs
    }

    #[inline(always)]
    pub fn universe_len(&self) -> usize {
        self.n
    }

    #[inline(always)]
    pub fn insert(&mut self, idx: usize) {
        debug_assert!(idx < self.n);
        self.words[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline(always)]
    pub fn remove(&mut self, idx: usize) {
        debug_assert!(idx < self.n);
        self.words[idx >> 6] &= !(1u64 << (idx & 63));
    }

    #[inline(always)]
    pub fn contains(&self, idx: usize) -> bool {
        debug_assert!(idx < self.n);
        (self.words[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    #[inline]
    pub fn count(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        debug_assert_eq!(self.n, other.n);
        self.words
            .iter()
            .zip(other.words.iter())
            .all(|(&a, &b)| (a & !b) == 0)
    }

    #[inline]
    pub fn intersect_with(&mut self, other: &Self) {
        debug_assert_eq!(self.n, other.n);
        for (a, &b) in self.words.iter_mut().zip(other.words.iter()) {
            *a &= b;
        }
    }

    #[inline]
    pub fn intersection(&self, other: &Self) -> Self {
        debug_assert_eq!(self.n, other.n);
        let words = self
            .words
            .iter()
            .zip(other.words.iter())
            .map(|(&a, &b)| a & b)
            .collect();
        Self { words, n: self.n }
    }

    #[inline]
    pub fn to_ids(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.count());
        for (wi, &w0) in self.words.iter().enumerate() {
            let mut w = w0;
            let base = (wi << 6) as u32;
            while w != 0 {
                let tz = w.trailing_zeros();
                out.push(base + tz);
                w &= w - 1;
            }
        }
        out
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        &self.words
    }
}
