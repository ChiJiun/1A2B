use std::fmt;

/// Feedback (A, B) where A = exact positional matches, B = misplaced symbol matches.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Feedback {
    pub a: u8,
    pub b: u8,
}

impl Feedback {
    #[inline(always)]
    pub const fn new(a: u8, b: u8) -> Self {
        Self { a, b }
    }
}

impl fmt::Display for Feedback {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}A{}B", self.a, self.b)
    }
}

/// Generalized AB(p, c) game without repetition.
///
/// - `p`: code length (`1 <= p <= c`)
/// - `c`: alphabet size (`symbols = {0, ..., c-1}`)
/// - All `N = P(c, p)` ordered `p`-tuples of distinct symbols are enumerated in
///   strict lexicographical order.
/// - For `p <= 12 && c <= 16`, every code is additionally stored in a 64-bit
///   branchless SWAR-packed format (`16`-bit symbol mask + `p` 4-bit nibbles)
///   for cache-resident, zero-branch feedback evaluation.
#[derive(Clone)]
pub struct Game {
    pub p: usize,
    pub c: usize,
    pub num_codes: usize,
    /// Flattened codes: `codes_flat[id * p .. (id + 1) * p]`.
    pub codes_flat: Vec<u8>,
    /// Fast packed representation when `p <= 12 && c <= 16`.
    pub packed: Vec<u64>,
    pub use_packed: bool,
    pub nibble_mask: u64,
    /// Falling-factorial strides for O(p) lexicographical ranking.
    pub rank_strides: Vec<usize>,
    /// All attainable feedbacks for AB(p, c) in canonical order; terminal `(p, 0)` is LAST.
    pub feedbacks: Vec<Feedback>,
    pub terminal_fb_idx: usize,
    pub num_nonterm_fb: usize,
    /// Flat lookup table indexed by `a * (p + 1) + b -> fb_idx` (`0xFF` if impossible).
    pub fb_to_idx: Vec<u8>,
}

impl Game {
    pub fn new(p: usize, c: usize) -> Self {
        assert!(p >= 1, "code length p must be >= 1");
        assert!(p <= c, "must have p <= c (without repetition)");
        assert!(c <= 32, "current fast bitmask implementation supports c <= 32");

        let num_codes = falling_factorial(c, p);
        let mut rank_strides = vec![1usize; p];
        for j in 0..p {
            rank_strides[j] = falling_factorial(c - 1 - j, p - 1 - j);
        }

        let mut codes_flat = Vec::with_capacity(num_codes * p);
        let mut cur = vec![0u8; p];
        let mut used = vec![false; c];
        enumerate_codes(p, c, 0, &mut cur, &mut used, &mut codes_flat);
        assert_eq!(codes_flat.len(), num_codes * p);

        let use_packed = p <= 12 && c <= 16;
        let nibble_mask = if use_packed {
            ((1u64 << (4 * p)) - 1) / 15
        } else {
            0
        };
        let packed = if use_packed {
            let mut pk = Vec::with_capacity(num_codes);
            for id in 0..num_codes {
                pk.push(pack_code(&codes_flat[id * p..(id + 1) * p]));
            }
            pk
        } else {
            Vec::new()
        };

        // Compute exact attainable feedbacks mathematically AND verify against g_0 = (0..p-1).
        let min_common = if 2 * p > c { 2 * p - c } else { 0 };
        let mut feedbacks = Vec::new();
        for a in 0..=p {
            for b in 0..=(p - a) {
                if a + b < min_common {
                    continue;
                }
                if a == p - 1 && b == 1 {
                    continue;
                }
                if a == p - 1 && b == 0 && p == c {
                    continue;
                }
                if a == p && b == 0 {
                    continue; // place terminal last
                }
                feedbacks.push(Feedback::new(a as u8, b as u8));
            }
        }
        let num_nonterm_fb = feedbacks.len();
        feedbacks.push(Feedback::new(p as u8, 0));
        let terminal_fb_idx = num_nonterm_fb;

        let mut fb_to_idx = vec![0xFFu8; (p + 1) * (p + 1)];
        for (idx, fb) in feedbacks.iter().enumerate() {
            fb_to_idx[fb.a as usize * (p + 1) + fb.b as usize] = idx as u8;
        }

        let game = Self {
            p,
            c,
            num_codes,
            codes_flat,
            packed,
            use_packed,
            nibble_mask,
            rank_strides,
            feedbacks,
            terminal_fb_idx,
            num_nonterm_fb,
            fb_to_idx,
        };

        // Self-check: verify every attainable feedback actually occurs for g_0 = id 0.
        let mut seen = vec![false; game.feedbacks.len()];
        for s in 0..num_codes {
            let idx = game.feedback_idx(0, s as u32);
            seen[idx] = true;
        }
        for (idx, &ok) in seen.iter().enumerate() {
            assert!(
                ok,
                "Internal invariant failed: feedback {} marked attainable for AB({},{}) never occurred",
                game.feedbacks[idx], p, c
            );
        }

        game
    }

    #[inline(always)]
    pub fn code(&self, id: u32) -> &[u8] {
        let start = (id as usize) * self.p;
        &self.codes_flat[start..start + self.p]
    }

    /// Map any legal code slice to its exact lexicographical ID in O(p) time.
    #[inline]
    pub fn code_to_id(&self, code: &[u8]) -> u32 {
        debug_assert_eq!(code.len(), self.p);
        let mut id = 0usize;
        let mut used: u32 = 0;
        for j in 0..self.p {
            let sym = code[j] as u32;
            debug_assert!((sym as usize) < self.c);
            debug_assert!((used & (1u32 << sym)) == 0);
            let smaller_used = (used & ((1u32 << sym) - 1)).count_ones();
            let rank = (sym - smaller_used) as usize;
            id += rank * self.rank_strides[j];
            used |= 1u32 << sym;
        }
        id as u32
    }

    /// Compute feedback index `(0..feedbacks.len())` between guess ID `g` and secret ID `s`.
    #[inline(always)]
    pub fn feedback_idx(&self, g: u32, s: u32) -> usize {
        if self.use_packed {
            let gp = unsafe { *self.packed.get_unchecked(g as usize) };
            let sp = unsafe { *self.packed.get_unchecked(s as usize) };
            self.feedback_idx_packed(gp, sp)
        } else {
            let fb = compute_feedback_slice(self.code(g), self.code(s));
            self.fb_to_idx[fb.a as usize * (self.p + 1) + fb.b as usize] as usize
        }
    }

    #[inline(always)]
    pub fn feedback_idx_packed(&self, gp: u64, sp: u64) -> usize {
        let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
        let diff = (gp ^ sp) >> 16;
        let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & self.nibble_mask;
        let exact = self.p - (nz.count_ones() as usize);
        let misplaced = common - exact;
        unsafe { *self.fb_to_idx.get_unchecked(exact * (self.p + 1) + misplaced) as usize }
    }

    #[inline(always)]
    pub fn feedback(&self, g: u32, s: u32) -> Feedback {
        self.feedbacks[self.feedback_idx(g, s)]
    }

    #[inline]
    pub fn parse_feedback(&self, s: &str) -> Option<usize> {
        let s = s.trim();
        let a_pos = s.find('A')?;
        let b_pos = s.find('B')?;
        if b_pos <= a_pos {
            return None;
        }
        let a: usize = s[..a_pos].parse().ok()?;
        let b: usize = s[a_pos + 1..b_pos].parse().ok()?;
        if a > self.p || b > self.p {
            return None;
        }
        let idx = self.fb_to_idx[a * (self.p + 1) + b];
        if idx == 0xFF {
            None
        } else {
            Some(idx as usize)
        }
    }

    /// Format code as comma-separated 0-based integers (canonical unambiguous format for any c).
    pub fn format_code(&self, id: u32) -> String {
        let c = self.code(id);
        let mut s = String::with_capacity(self.p * 3);
        for (i, &sym) in c.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&sym.to_string());
        }
        s
    }

    /// Count bucket sizes of `cands` under guess `g`.
    #[inline]
    pub fn partition_counts(&self, g: u32, cands: &[u32], counts: &mut [u32]) {
        counts.fill(0);
        if self.use_packed {
            let gp = self.packed[g as usize];
            let p = self.p;
            let p1 = p + 1;
            let nmask = self.nibble_mask;
            let fb_map = &self.fb_to_idx;
            let packed = &self.packed;
            for &s in cands {
                let sp = unsafe { *packed.get_unchecked(s as usize) };
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                unsafe {
                    *counts.get_unchecked_mut(idx) += 1;
                }
            }
        } else {
            for &s in cands {
                let idx = self.feedback_idx(g, s);
                counts[idx] += 1;
            }
        }
    }

    /// Partition `cands` into explicit buckets indexed by feedback index.
    pub fn partition_buckets(&self, g: u32, cands: &[u32]) -> Vec<Vec<u32>> {
        let mut buckets = vec![Vec::new(); self.feedbacks.len()];
        if self.use_packed {
            let gp = self.packed[g as usize];
            let p = self.p;
            let p1 = p + 1;
            let nmask = self.nibble_mask;
            let fb_map = &self.fb_to_idx;
            let packed = &self.packed;
            for &s in cands {
                let sp = unsafe { *packed.get_unchecked(s as usize) };
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                buckets[idx].push(s);
            }
        } else {
            for &s in cands {
                let idx = self.feedback_idx(g, s);
                buckets[idx].push(s);
            }
        }
        buckets
    }

    /// Filter `cands` to those matching `(g, fb_idx)`.
    pub fn filter_candidates(&self, g: u32, fb_idx: usize, cands: &[u32]) -> Vec<u32> {
        let mut out = Vec::new();
        if self.use_packed {
            let gp = self.packed[g as usize];
            let p = self.p;
            let p1 = p + 1;
            let nmask = self.nibble_mask;
            let fb_map = &self.fb_to_idx;
            let packed = &self.packed;
            for &s in cands {
                let sp = unsafe { *packed.get_unchecked(s as usize) };
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                if idx == fb_idx {
                    out.push(s);
                }
            }
        } else {
            for &s in cands {
                if self.feedback_idx(g, s) == fb_idx {
                    out.push(s);
                }
            }
        }
        out
    }

    /// Check in one pass whether guess `g` resolves `cands` in at most 2 moves:
    /// i.e. every non-terminal feedback bucket has size <= 1.
    #[inline]
    pub fn is_2_solvable_by(&self, g: u32, cands: &[u32]) -> bool {
        let term = self.terminal_fb_idx;
        let mut seen_mask: u64 = 0;
        debug_assert!(self.feedbacks.len() <= 64);
        if self.use_packed {
            let gp = self.packed[g as usize];
            let p = self.p;
            let p1 = p + 1;
            let nmask = self.nibble_mask;
            let fb_map = &self.fb_to_idx;
            let packed = &self.packed;
            for &s in cands {
                let sp = unsafe { *packed.get_unchecked(s as usize) };
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                if idx != term {
                    let bit = 1u64 << idx;
                    if (seen_mask & bit) != 0 {
                        return false;
                    }
                    seen_mask |= bit;
                }
            }
            true
        } else {
            for &s in cands {
                let idx = self.feedback_idx(g, s);
                if idx != term {
                    let bit = 1u64 << idx;
                    if (seen_mask & bit) != 0 {
                        return false;
                    }
                    seen_mask |= bit;
                }
            }
            true
        }
    }

    /// Count distinct feedbacks of `g` on `cands` (which equals the max number of
    /// secrets in `cands` solvable in 2 steps starting with `g`).
    #[inline]
    pub fn distinct_feedbacks_count(&self, g: u32, cands: &[u32]) -> usize {
        let mut seen_mask: u64 = 0;
        debug_assert!(self.feedbacks.len() <= 64);
        if self.use_packed {
            let gp = self.packed[g as usize];
            let p = self.p;
            let p1 = p + 1;
            let nmask = self.nibble_mask;
            let fb_map = &self.fb_to_idx;
            let packed = &self.packed;
            for &s in cands {
                let sp = unsafe { *packed.get_unchecked(s as usize) };
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                seen_mask |= 1u64 << idx;
            }
        } else {
            for &s in cands {
                seen_mask |= 1u64 << self.feedback_idx(g, s);
            }
        }
        seen_mask.count_ones() as usize
    }
}

#[inline]
pub fn pack_code(code: &[u8]) -> u64 {
    let mut mask: u64 = 0;
    let mut nibs: u64 = 0;
    for (j, &sym) in code.iter().enumerate() {
        mask |= 1u64 << sym;
        nibs |= (sym as u64) << (4 * j);
    }
    mask | (nibs << 16)
}

pub fn compute_feedback_slice(g: &[u8], s: &[u8]) -> Feedback {
    debug_assert_eq!(g.len(), s.len());
    let mut exact = 0u8;
    let mut g_mask: u32 = 0;
    let mut s_mask: u32 = 0;
    for i in 0..g.len() {
        if g[i] == s[i] {
            exact += 1;
        }
        g_mask |= 1u32 << g[i];
        s_mask |= 1u32 << s[i];
    }
    let common = (g_mask & s_mask).count_ones() as u8;
    Feedback::new(exact, common - exact)
}

pub fn falling_factorial(c: usize, p: usize) -> usize {
    let mut acc = 1usize;
    for i in 0..p {
        acc = acc.checked_mul(c - i).expect("P(c,p) overflowed usize");
    }
    acc
}

fn enumerate_codes(
    p: usize,
    c: usize,
    depth: usize,
    cur: &mut [u8],
    used: &mut [bool],
    out: &mut Vec<u8>,
) {
    if depth == p {
        out.extend_from_slice(cur);
        return;
    }
    for sym in 0..c {
        if !used[sym] {
            used[sym] = true;
            cur[depth] = sym as u8;
            enumerate_codes(p, c, depth + 1, cur, used, out);
            used[sym] = false;
        }
    }
}
