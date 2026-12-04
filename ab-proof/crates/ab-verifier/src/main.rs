//! Standalone, completely independent proof verifier for Generalized AB(p, c) without repetition.
//!
//! Zero dependency on `ab-core` or `ab-solver`. Re-implements enumeration, feedback,
//! symmetry group stabilizers, exact/sound capacity bounds, strategy replay, and
//! refutation DAG verification directly from the mathematical rules of AB(p, c).

use std::env;
use std::fs;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;
use std::time::Instant;

// =============================================================================
// Independent SHA-256 (FIPS 180-4)
// =============================================================================

const SHA_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }
    let mut out = String::with_capacity(64);
    for w in state {
        out.push_str(&format!("{:08x}", w));
    }
    out
}

// =============================================================================
// Independent AB(p, c) Rules Engine
// =============================================================================

struct Rules {
    p: usize,
    c: usize,
    n: usize,
    codes: Vec<u8>,       // flat n * p
    packed: Vec<u64>,     // fast bit-packed mirror, self-verified against textbook rule
    use_packed: bool,
    nibble_mask: u64,
    strides: Vec<usize>,
    fbs: Vec<(u8, u8)>,   // non-terminal first, terminal (p, 0) last
    num_nonterm: usize,
    term_idx: usize,
    fb_map: Vec<u8>,
}

impl Rules {
    fn new(p: usize, c: usize) -> Self {
        assert!(p >= 1 && p <= c && c <= 32, "invalid AB({},{})", p, c);
        let mut n = 1usize;
        for i in 0..p {
            n *= c - i;
        }
        let mut strides = vec![1usize; p];
        for j in 0..p {
            let mut st = 1usize;
            for i in 0..(p - 1 - j) {
                st *= (c - 1 - j) - i;
            }
            strides[j] = st;
        }

        let mut codes = Vec::with_capacity(n * p);
        let mut cur = vec![0u8; p];
        let mut used = vec![false; c];
        fn gen(
            p: usize,
            c: usize,
            d: usize,
            cur: &mut [u8],
            used: &mut [bool],
            out: &mut Vec<u8>,
        ) {
            if d == p {
                out.extend_from_slice(cur);
                return;
            }
            for s in 0..c {
                if !used[s] {
                    used[s] = true;
                    cur[d] = s as u8;
                    gen(p, c, d + 1, cur, used, out);
                    used[s] = false;
                }
            }
        }
        gen(p, c, 0, &mut cur, &mut used, &mut codes);
        assert_eq!(codes.len(), n * p);

        // Discover attainable feedbacks directly by evaluating g_0 = id 0 against all secrets!
        let mut seen = vec![false; (p + 1) * (p + 1)];
        let g0 = &codes[0..p];
        for id in 0..n {
            let s = &codes[id * p..(id + 1) * p];
            let (a, b) = textbook_feedback(g0, s);
            seen[a as usize * (p + 1) + b as usize] = true;
        }
        let mut fbs = Vec::new();
        for a in 0..=p {
            for b in 0..=(p - a) {
                if seen[a * (p + 1) + b] && !(a == p && b == 0) {
                    fbs.push((a as u8, b as u8));
                }
            }
        }
        let num_nonterm = fbs.len();
        fbs.push((p as u8, 0));
        let term_idx = num_nonterm;

        let mut fb_map = vec![0xFFu8; (p + 1) * (p + 1)];
        for (idx, &(a, b)) in fbs.iter().enumerate() {
            fb_map[a as usize * (p + 1) + b as usize] = idx as u8;
        }

        let use_packed = p <= 12 && c <= 16;
        let nibble_mask = if use_packed {
            ((1u64 << (4 * p)) - 1) / 15
        } else {
            0
        };
        let packed = if use_packed {
            (0..n)
                .map(|id| {
                    let cd = &codes[id * p..(id + 1) * p];
                    let mut m = 0u64;
                    let mut nibs = 0u64;
                    for (j, &sym) in cd.iter().enumerate() {
                        m |= 1u64 << sym;
                        nibs |= (sym as u64) << (4 * j);
                    }
                    m | (nibs << 16)
                })
                .collect()
        } else {
            Vec::new()
        };

        let rules = Self {
            p,
            c,
            n,
            codes,
            packed,
            use_packed,
            nibble_mask,
            strides,
            fbs,
            num_nonterm,
            term_idx,
            fb_map,
        };

        // Self-verify packed feedback against textbook loop on a thorough sample
        if use_packed {
            let step = (n / 128).max(1);
            for gi in (0..n).step_by(step) {
                for si in (0..n).step_by(step) {
                    let (a1, b1) = textbook_feedback(rules.code(gi as u32), rules.code(si as u32));
                    let idx = rules.fb_idx(gi as u32, si as u32);
                    assert_eq!(rules.fbs[idx], (a1, b1), "packed feedback self-check failed");
                }
            }
        }
        rules
    }

    #[inline(always)]
    fn code(&self, id: u32) -> &[u8] {
        let s = (id as usize) * self.p;
        &self.codes[s..s + self.p]
    }

    fn parse_code(&self, tok: &str) -> Result<u32, String> {
        let parts: Vec<&str> = tok.split(',').collect();
        if parts.len() != self.p {
            return Err(format!("code '{}' does not have length {}", tok, self.p));
        }
        let mut syms = Vec::with_capacity(self.p);
        let mut seen = vec![false; self.c];
        for part in parts {
            let v: usize = part
                .parse()
                .map_err(|_| format!("invalid symbol '{}' in code '{}'", part, tok))?;
            if v >= self.c {
                return Err(format!("symbol {} out of range 0..{}", v, self.c));
            }
            if seen[v] {
                return Err(format!("duplicate symbol {} in code '{}'", v, tok));
            }
            seen[v] = true;
            syms.push(v as u8);
        }
        Ok(self.code_to_id(&syms))
    }

    fn code_to_id(&self, code: &[u8]) -> u32 {
        let mut id = 0usize;
        let mut used = 0u32;
        for j in 0..self.p {
            let sym = code[j] as u32;
            let smaller = (used & ((1u32 << sym) - 1)).count_ones();
            id += ((sym - smaller) as usize) * self.strides[j];
            used |= 1u32 << sym;
        }
        id as u32
    }

    fn parse_fb(&self, tok: &str) -> Result<usize, String> {
        let a_pos = tok.find('A').ok_or_else(|| format!("bad fb '{}'", tok))?;
        let b_pos = tok.find('B').ok_or_else(|| format!("bad fb '{}'", tok))?;
        if b_pos <= a_pos || b_pos + 1 != tok.len() {
            return Err(format!("bad fb '{}'", tok));
        }
        let a: usize = tok[..a_pos].parse().map_err(|_| format!("bad fb '{}'", tok))?;
        let b: usize = tok[a_pos + 1..b_pos]
            .parse()
            .map_err(|_| format!("bad fb '{}'", tok))?;
        if a > self.p || b > self.p {
            return Err(format!("out-of-range fb '{}'", tok));
        }
        let idx = self.fb_map[a * (self.p + 1) + b];
        if idx == 0xFF {
            return Err(format!("impossible fb '{}' for AB({},{})", tok, self.p, self.c));
        }
        Ok(idx as usize)
    }

    #[inline(always)]
    fn fb_idx(&self, g: u32, s: u32) -> usize {
        if self.use_packed {
            let gp = unsafe { *self.packed.get_unchecked(g as usize) };
            let sp = unsafe { *self.packed.get_unchecked(s as usize) };
            let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
            let diff = (gp ^ sp) >> 16;
            let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & self.nibble_mask;
            let exact = self.p - (nz.count_ones() as usize);
            let misplaced = common - exact;
            unsafe { *self.fb_map.get_unchecked(exact * (self.p + 1) + misplaced) as usize }
        } else {
            let (a, b) = textbook_feedback(self.code(g), self.code(s));
            self.fb_map[a as usize * (self.p + 1) + b as usize] as usize
        }
    }

    fn filter(&self, g: u32, fb: usize, cands: &[u32]) -> Vec<u32> {
        cands
            .iter()
            .copied()
            .filter(|&s| self.fb_idx(g, s) == fb)
            .collect()
    }

    fn distinct_fb_count(&self, g: u32, cands: &[u32]) -> usize {
        let mut mask = 0u64;
        for &s in cands {
            mask |= 1u64 << self.fb_idx(g, s);
        }
        mask.count_ones() as usize
    }

    fn is_2_solvable_by(&self, g: u32, cands: &[u32]) -> bool {
        let mut mask = 0u64;
        let term = self.term_idx;
        for &s in cands {
            let idx = self.fb_idx(g, s);
            if idx != term {
                let bit = 1u64 << idx;
                if (mask & bit) != 0 {
                    return false;
                }
                mask |= bit;
            }
        }
        true
    }
}

fn textbook_feedback(g: &[u8], s: &[u8]) -> (u8, u8) {
    let mut a = 0u8;
    let mut common = 0u8;
    for i in 0..g.len() {
        if g[i] == s[i] {
            a += 1;
        }
        for j in 0..s.len() {
            if g[i] == s[j] {
                common += 1;
                break;
            }
        }
    }
    (a, common - a)
}

// =============================================================================
// Independent Stabilizer & Symmetry Verification
// =============================================================================

struct PosElem {
    rho: Vec<u8>,
    rho_inv: Vec<u8>,
    sigma_used: Vec<u8>,
}

struct VerifierStab {
    is_full: bool,
    unused: Vec<u8>,
    pos_elems: Vec<PosElem>,
}

impl VerifierStab {
    fn from_history(rules: &Rules, hist_g: &[u32]) -> Self {
        if hist_g.is_empty() {
            return Self {
                is_full: true,
                unused: (0..rules.c as u8).collect(),
                pos_elems: Vec::new(),
            };
        }
        let p = rules.p;
        let c = rules.c;
        let mut used = vec![false; c];
        for &gid in hist_g {
            for &sym in rules.code(gid) {
                used[sym as usize] = true;
            }
        }
        let unused: Vec<u8> = (0..c as u8).filter(|&s| !used[s as usize]).collect();

        let mut rho: Vec<u8> = (0..p as u8).collect();
        let mut pos_elems = Vec::new();
        loop {
            let mut sigma_used = vec![0xFFu8; c];
            let mut img_used = vec![false; c];
            let mut ok = true;
            'chk: for &gid in hist_g {
                let cd = rules.code(gid);
                for j in 0..p {
                    let u = cd[j] as usize;
                    let v = cd[rho[j] as usize];
                    if sigma_used[u] == 0xFF {
                        if img_used[v as usize] {
                            ok = false;
                            break 'chk;
                        }
                        sigma_used[u] = v;
                        img_used[v as usize] = true;
                    } else if sigma_used[u] != v {
                        ok = false;
                        break 'chk;
                    }
                }
            }
            if ok {
                let mut rho_inv = vec![0u8; p];
                for j in 0..p {
                    rho_inv[rho[j] as usize] = j as u8;
                }
                // Explicit soundness self-check: verify every history guess is fixed!
                for &gid in hist_g {
                    let cd = rules.code(gid);
                    for j in 0..p {
                        assert_eq!(sigma_used[cd[j] as usize], cd[rho[j] as usize]);
                    }
                }
                pos_elems.push(PosElem {
                    rho: rho.clone(),
                    rho_inv,
                    sigma_used,
                });
            }
            if !next_perm(&mut rho) {
                break;
            }
        }
        Self {
            is_full: false,
            unused,
            pos_elems,
        }
    }

    fn is_trivial(&self) -> bool {
        !self.is_full && self.pos_elems.len() == 1 && self.unused.len() <= 1
    }

    fn refine(&self, rules: &Rules, gid: u32) -> Self {
        if self.is_full {
            return Self::from_history(rules, &[gid]);
        }
        if self.is_trivial() {
            return Self {
                is_full: false,
                unused: self.unused.clone(),
                pos_elems: vec![PosElem {
                    rho: self.pos_elems[0].rho.clone(),
                    rho_inv: self.pos_elems[0].rho_inv.clone(),
                    sigma_used: self.pos_elems[0].sigma_used.clone(),
                }],
            };
        }
        let cd = rules.code(gid);
        if self.pos_elems.len() == 1 {
            let mut su = self.pos_elems[0].sigma_used.clone();
            for &sym in cd {
                if su[sym as usize] == 0xFF {
                    su[sym as usize] = sym;
                }
            }
            let unused: Vec<u8> = self
                .unused
                .iter()
                .copied()
                .filter(|&s| su[s as usize] == 0xFF)
                .collect();
            return Self {
                is_full: false,
                unused,
                pos_elems: vec![PosElem {
                    rho: self.pos_elems[0].rho.clone(),
                    rho_inv: self.pos_elems[0].rho_inv.clone(),
                    sigma_used: su,
                }],
            };
        }
        let mut new_elems = Vec::new();
        for elem in &self.pos_elems {
            let mut su = elem.sigma_used.clone();
            let mut img = vec![false; rules.c];
            for &v in &su {
                if v != 0xFF {
                    img[v as usize] = true;
                }
            }
            let mut ok = true;
            for j in 0..rules.p {
                let u = cd[j] as usize;
                let v = cd[elem.rho[j] as usize];
                if su[u] == 0xFF {
                    if img[v as usize] {
                        ok = false;
                        break;
                    }
                    su[u] = v;
                    img[v as usize] = true;
                } else if su[u] != v {
                    ok = false;
                    break;
                }
            }
            if ok {
                new_elems.push(PosElem {
                    rho: elem.rho.clone(),
                    rho_inv: elem.rho_inv.clone(),
                    sigma_used: su,
                });
            }
        }
        let su0 = &new_elems[0].sigma_used;
        let unused: Vec<u8> = (0..rules.c as u8)
            .filter(|&s| su0[s as usize] == 0xFF)
            .collect();
        Self {
            is_full: false,
            unused,
            pos_elems: new_elems,
        }
    }

    fn is_canon(&self, rules: &Rules, gid: u32) -> bool {
        if self.is_full {
            return gid == 0;
        }
        let cd = rules.code(gid);
        if self.pos_elems.len() == 1 {
            if self.unused.len() <= 1 {
                return true;
            }
            let su = &self.pos_elems[0].sigma_used;
            let mut nu = 0usize;
            for &sym in cd {
                if su[sym as usize] == 0xFF {
                    if sym != self.unused[nu] {
                        return false;
                    }
                    nu += 1;
                }
            }
            return true;
        }
        for elem in &self.pos_elems {
            let mut nu = 0usize;
            for k in 0..rules.p {
                let u = cd[elem.rho_inv[k] as usize] as usize;
                let val = if elem.sigma_used[u] != 0xFF {
                    elem.sigma_used[u]
                } else {
                    let v = self.unused[nu];
                    nu += 1;
                    v
                };
                if val < cd[k] {
                    return false;
                } else if val > cd[k] {
                    break;
                }
            }
        }
        true
    }

    /// Explicitly mark EVERY legal guess in the `Stab(H)`-orbit of `gid` as covered!
    /// Never trusts solver's canonical order or orbit counts.
    fn mark_orbit(&self, rules: &Rules, gid: u32, covered: &mut [bool]) {
        if self.is_full {
            covered.fill(true);
            return;
        }
        let cd = rules.code(gid);
        let p = rules.p;
        let su0 = &self.pos_elems[0].sigma_used;
        let mut unused_in_cd = Vec::new();
        for &sym in cd {
            if su0[sym as usize] == 0xFF {
                unused_in_cd.push(sym);
            }
        }
        let k_u = unused_in_cd.len();
        let mut sym_slot = vec![0xFFu8; rules.c];
        for (slot, &sym) in unused_in_cd.iter().enumerate() {
            sym_slot[sym as usize] = slot as u8;
        }

        let mut placements = Vec::new();
        let mut cur = vec![0u8; k_u];
        let mut used_f = vec![false; self.unused.len()];
        fn gen_pl(
            items: &[u8],
            k: usize,
            d: usize,
            cur: &mut [u8],
            used: &mut [bool],
            out: &mut Vec<Vec<u8>>,
        ) {
            if d == k {
                out.push(cur.to_vec());
                return;
            }
            for i in 0..items.len() {
                if !used[i] {
                    used[i] = true;
                    cur[d] = items[i];
                    gen_pl(items, k, d + 1, cur, used, out);
                    used[i] = false;
                }
            }
        }
        gen_pl(&self.unused, k_u, 0, &mut cur, &mut used_f, &mut placements);
        if placements.is_empty() {
            placements.push(Vec::new());
        }

        let mut buf = vec![0u8; p];
        for elem in &self.pos_elems {
            for pl in &placements {
                for j in 0..p {
                    let sym = cd[j] as usize;
                    let m = elem.sigma_used[sym];
                    let img = if m != 0xFF {
                        m
                    } else {
                        pl[sym_slot[sym] as usize]
                    };
                    buf[elem.rho[j] as usize] = img;
                }
                let id = rules.code_to_id(&buf);
                covered[id as usize] = true;
            }
        }
    }

    fn orbit_reps(&self, rules: &Rules) -> Vec<u32> {
        if self.is_full {
            return vec![0];
        }
        if self.is_trivial() {
            return (0..rules.n as u32).collect();
        }
        (0..rules.n as u32)
            .filter(|&g| self.is_canon(rules, g))
            .collect()
    }
}

fn next_perm(arr: &mut [u8]) -> bool {
    if arr.len() <= 1 {
        return false;
    }
    let mut i = arr.len() - 1;
    while i > 0 && arr[i - 1] >= arr[i] {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    let mut j = arr.len() - 1;
    while arr[j] <= arr[i - 1] {
        j -= 1;
    }
    arr.swap(i - 1, j);
    arr[i..].reverse();
    true
}

// =============================================================================
// Independent Sound Capacity Bounds Recomputation
// =============================================================================

struct VerifierCap {
    cap2_global: usize,
    cap2_bucket: Vec<usize>,
    cap3_global: usize,
    cap3_bucket: Vec<usize>,
    cap4_global: usize,
    cap4_bucket_ub: Vec<usize>,
    cap5_global_ub: usize,
    info_bound: Vec<usize>,
}

impl VerifierCap {
    fn compute(rules: &Rules, threads: usize) -> Self {
        let m = rules.num_nonterm;
        let n = rules.n;
        let mut info_bound = vec![0usize; 12];
        info_bound[1] = 1;
        for d in 2..info_bound.len() {
            info_bound[d] = 1usize
                .saturating_add(m.saturating_mul(info_bound[d - 1]))
                .min(n);
        }

        let mut g0_buckets = vec![Vec::new(); rules.fbs.len()];
        for s in 0..n as u32 {
            g0_buckets[rules.fb_idx(0, s)].push(s);
        }
        let stab0 = VerifierStab::from_history(rules, &[0]);
        let g2_reps = stab0.orbit_reps(rules);

        let cap2_global = (m + 1).min(n);
        let mut cap2_bucket = vec![0usize; m];
        for r in 0..m {
            let b = &g0_buckets[r];
            let max_p = b.len().min(cap2_global);
            let mut best = 0usize;
            for &g2 in &g2_reps {
                let df = rules.distinct_fb_count(g2, b);
                if df > best {
                    best = df;
                    if best == max_p {
                        break;
                    }
                }
            }
            cap2_bucket[r] = best;
        }
        let cap3_global = (1 + cap2_bucket.iter().sum::<usize>()).min(n);

        // Exact cap_3(C(g_0, r))
        let nt = threads.max(1).min(g2_reps.len().max(1));
        let ch_sz = (g2_reps.len() + nt - 1) / nt;
        let parts: Vec<Vec<usize>> = thread::scope(|s| {
            let mut hs = Vec::new();
            for chunk in g2_reps.chunks(ch_sz) {
                let g0b = &g0_buckets;
                let c2b = &cap2_bucket;
                hs.push(s.spawn(move || {
                    let mut loc = vec![0usize; m];
                    for &g2 in chunk {
                        let stab02 = VerifierStab::from_history(rules, &[0, g2]);
                        let g3_reps = stab02.orbit_reps(rules);
                        let g2_r = rules.fb_idx(0, g2);
                        for r in 0..m {
                            let mut sub = vec![Vec::new(); rules.fbs.len()];
                            for &sec in &g0b[r] {
                                sub[rules.fb_idx(g2, sec)].push(sec);
                            }
                            let mut total = if g2_r == r { 1 } else { 0 };
                            let mut opt = total;
                            for r2 in 0..m {
                                let sz = sub[r2].len();
                                if sz > 0 {
                                    opt += sz.min(c2b[r]).min(c2b[r2]);
                                }
                            }
                            if opt <= loc[r] {
                                continue;
                            }
                            for r2 in 0..m {
                                let sz = sub[r2].len();
                                if sz == 0 {
                                    continue;
                                }
                                let ub = sz.min(c2b[r]).min(c2b[r2]);
                                let c2 = if sz <= 1 {
                                    sz
                                } else {
                                    let mut best_c2 = 0usize;
                                    for &g3 in &g3_reps {
                                        let df = rules.distinct_fb_count(g3, &sub[r2]);
                                        if df > best_c2 {
                                            best_c2 = df;
                                            if best_c2 == ub {
                                                break;
                                            }
                                        }
                                    }
                                    best_c2
                                };
                                total += c2;
                                opt -= ub - c2;
                                if opt <= loc[r] {
                                    break;
                                }
                            }
                            if total > loc[r] {
                                loc[r] = total;
                            }
                        }
                    }
                    loc
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });

        let mut cap3_bucket = vec![0usize; m];
        for p_vec in parts {
            for r in 0..m {
                cap3_bucket[r] = cap3_bucket[r].max(p_vec[r]);
            }
        }
        for r in 0..m {
            cap3_bucket[r] = cap3_bucket[r].min(g0_buckets[r].len());
        }
        let cap4_global = (1 + cap3_bucket.iter().sum::<usize>()).min(n);

        // Sound cap_4_bucket_ub[r]
        let mut cap4_bucket_ub = vec![0usize; m];
        let mut cnt = vec![0usize; rules.fbs.len()];
        for r in 0..m {
            let b_r = &g0_buckets[r];
            let mut best = 0usize;
            for &g2 in &g2_reps {
                cnt.fill(0);
                for &sec in b_r {
                    cnt[rules.fb_idx(g2, sec)] += 1;
                }
                let mut total = if rules.fb_idx(0, g2) == r { 1 } else { 0 };
                for r2 in 0..m {
                    if cnt[r2] > 0 {
                        total += cnt[r2].min(cap3_bucket[r]).min(cap3_bucket[r2]);
                    }
                }
                if total > best {
                    best = total;
                }
            }
            cap4_bucket_ub[r] = best.min(b_r.len()).min(cap4_global);
        }
        let cap5_global_ub = (1 + cap4_bucket_ub.iter().sum::<usize>()).min(n);

        Self {
            cap2_global,
            cap2_bucket,
            cap3_global,
            cap3_bucket,
            cap4_global,
            cap4_bucket_ub,
            cap5_global_ub,
            info_bound,
        }
    }

    fn upper_bound(&self, depth: usize, hist_fbs: &[usize]) -> usize {
        match depth {
            0 => 0,
            1 => 1,
            2 => {
                let mut ub = self.cap2_global;
                for &r in hist_fbs {
                    ub = ub.min(self.cap2_bucket[r]);
                }
                ub
            }
            3 => {
                let mut ub = self.cap3_global;
                for &r in hist_fbs {
                    ub = ub.min(self.cap3_bucket[r]);
                }
                ub
            }
            4 => {
                let mut ub = self.cap4_global;
                for &r in hist_fbs {
                    ub = ub.min(self.cap4_bucket_ub[r]);
                }
                ub
            }
            5 => self.cap5_global_ub,
            d => self.info_bound.get(d).copied().unwrap_or(usize::MAX),
        }
    }

    fn bucket_ub(&self, child_depth: usize, hist_fbs: &[usize], new_fb: usize) -> usize {
        let base = self.upper_bound(child_depth, hist_fbs);
        match child_depth {
            0 => 0,
            1 => 1,
            2 => base.min(self.cap2_bucket[new_fb]),
            3 => base.min(self.cap3_bucket[new_fb]),
            4 => base.min(self.cap4_bucket_ub[new_fb]),
            _ => base,
        }
    }
}

// =============================================================================
// Upper-Bound Strategy Certificate Verification
// =============================================================================

fn verify_upper(path: &str) -> Result<(), String> {
    let t0 = Instant::now();
    let bytes = fs::read(path).map_err(|e| format!("read error: {}", e))?;
    let sha = sha256_hex(&bytes);
    let text = String::from_utf8(bytes).map_err(|e| format!("utf8 error: {}", e))?;
    let mut lines = text.lines();

    if lines.next() != Some("AB_STRATEGY_CERT v1") {
        return Err("missing header AB_STRATEGY_CERT v1".into());
    }
    let p: usize = parse_kv(lines.next(), "P")?;
    let c: usize = parse_kv(lines.next(), "C")?;
    let depth: usize = parse_kv(lines.next(), "DEPTH")?;
    let num_nodes: usize = parse_kv(lines.next(), "NODES")?;

    let rules = Rules::new(p, c);
    struct StratNode {
        guess: u32,
        children: Vec<(usize, usize)>,
    }
    let mut nodes: Vec<StratNode> = Vec::with_capacity(num_nodes);
    for expected_id in 0..num_nodes {
        let line = lines
            .next()
            .ok_or_else(|| format!("unexpected EOF at node {}", expected_id))?;
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.len() < 3 {
            return Err(format!("malformed node line {}", expected_id));
        }
        let id: usize = toks[0].parse().map_err(|_| "bad node id")?;
        if id != expected_id {
            return Err(format!("expected node id {}, got {}", expected_id, id));
        }
        let guess = rules.parse_code(toks[1])?;
        let nchild: usize = toks[2].parse().map_err(|_| "bad nchild")?;
        if toks.len() != 3 + nchild {
            return Err(format!("node {} child count mismatch", id));
        }
        let mut seen_fb = vec![false; rules.fbs.len()];
        let mut children = Vec::with_capacity(nchild);
        for &pair in &toks[3..] {
            let (fb_str, cid_str) = pair
                .split_once(':')
                .ok_or_else(|| format!("bad child edge '{}'", pair))?;
            let fb = rules.parse_fb(fb_str)?;
            if fb == rules.term_idx {
                return Err(format!("node {} has terminal child edge", id));
            }
            if seen_fb[fb] {
                return Err(format!("node {} has duplicate fb edge", id));
            }
            seen_fb[fb] = true;
            let cid: usize = cid_str.parse().map_err(|_| "bad child id")?;
            if cid >= num_nodes {
                return Err(format!("node {} child id {} out of bounds", id, cid));
            }
            children.push((fb, cid));
        }
        nodes.push(StratNode { guess, children });
    }
    if lines.next() != Some("END") {
        return Err("missing END footer".into());
    }
    if num_nodes == 0 {
        return Err("empty strategy tree".into());
    }

    // Replay EVERY legal secret from scratch!
    let mut depth_hist = vec![0usize; depth + 1];
    let mut visited_nodes = vec![false; num_nodes];
    let mut worst_depth = 0usize;
    let mut sum_steps: u64 = 0;

    for s in 0..rules.n as u32 {
        let mut cur = 0usize;
        let mut steps = 0usize;
        loop {
            visited_nodes[cur] = true;
            steps += 1;
            if steps > depth {
                return Err(format!(
                    "secret id={} exceeded depth budget {}",
                    s, depth
                ));
            }
            let node = &nodes[cur];
            let fb = rules.fb_idx(node.guess, s);
            if fb == rules.term_idx {
                if node.guess != s {
                    return Err(format!(
                        "terminal feedback claimed for guess={} != secret={}",
                        node.guess, s
                    ));
                }
                depth_hist[steps] += 1;
                sum_steps += steps as u64;
                if steps > worst_depth {
                    worst_depth = steps;
                }
                break;
            }
            let next_id = node
                .children
                .iter()
                .find(|&&(f, _)| f == fb)
                .map(|&(_, cid)| cid)
                .ok_or_else(|| {
                    format!(
                        "secret id={} missing child for fb={}A{}B at node {}",
                        s, rules.fbs[fb].0, rules.fbs[fb].1, cur
                    )
                })?;
            cur = next_id;
        }
    }

    let used_nodes = visited_nodes.iter().filter(|&&v| v).count();
    let elapsed = t0.elapsed().as_secs_f64();
    println!(
        "VERIFIED UPPER BOUND: AB({},{}) <= {} | worst_case={} | secrets={} | nodes={} (used={}) | avg={:.4} | hist={:?} | time={:.3}s | sha256={}",
        p,
        c,
        depth,
        worst_depth,
        rules.n,
        num_nodes,
        used_nodes,
        sum_steps as f64 / rules.n as f64,
        &depth_hist[1..=depth],
        elapsed,
        sha
    );
    Ok(())
}

// =============================================================================
// Lower-Bound Refutation DAG Certificate Verification
// =============================================================================

enum CertNode {
    Base0 { depth: usize },
    Base1 { depth: usize },
    Base2 { depth: usize },
    Base3 { depth: usize },
    Cap { depth: usize },
    Branch {
        depth: usize,
        entries: Vec<(u32, usize, usize)>,
    },
    Iso {
        depth: usize,
        target: usize,
        sigma: Vec<u8>,
        rho: Vec<u8>,
    },
}

impl CertNode {
    fn depth(&self) -> usize {
        match self {
            CertNode::Base0 { depth }
            | CertNode::Base1 { depth }
            | CertNode::Base2 { depth }
            | CertNode::Base3 { depth }
            | CertNode::Cap { depth }
            | CertNode::Branch { depth, .. }
            | CertNode::Iso { depth, .. } => *depth,
        }
    }

    fn is_stateless_leaf(&self) -> bool {
        matches!(
            self,
            CertNode::Base0 { .. }
                | CertNode::Base1 { .. }
                | CertNode::Base2 { .. }
                | CertNode::Base3 { .. }
                | CertNode::Cap { .. }
        )
    }
}

#[derive(Default)]
struct VerifyCounts {
    base0: AtomicU64,
    base1: AtomicU64,
    base2: AtomicU64,
    base3: AtomicU64,
    cap: AtomicU64,
    branch: AtomicU64,
    iso: AtomicU64,
}

#[inline(always)]
fn is_2_solvable_packed(rules: &Rules, g: u32, cands_packed: &[u64]) -> bool {
    let gp = unsafe { *rules.packed.get_unchecked(g as usize) };
    let p = rules.p;
    let p1 = p + 1;
    let nmask = rules.nibble_mask;
    let fb_map = &rules.fb_map;
    let term = rules.term_idx;
    let mut mask = 0u64;
    for &sp in cands_packed {
        let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
        let diff = (gp ^ sp) >> 16;
        let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
        let exact = p - (nz.count_ones() as usize);
        let misplaced = common - exact;
        let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
        if idx != term {
            let bit = 1u64 << idx;
            if (mask & bit) != 0 {
                return false;
            }
            mask |= bit;
        }
    }
    true
}

fn check_base2_with_stab(rules: &Rules, cands: &[u32], stab: &VerifierStab) -> bool {
    let n = cands.len();
    if n <= 2 {
        return false;
    }
    if rules.use_packed && n <= 32 {
        let mut pk_buf = [0u64; 32];
        for (i, &s) in cands.iter().enumerate() {
            pk_buf[i] = unsafe { *rules.packed.get_unchecked(s as usize) };
        }
        let cp = &pk_buf[..n];
        for &g in cands {
            if is_2_solvable_packed(rules, g, cp) {
                return false;
            }
        }
        if stab.is_trivial() {
            for g in 0..rules.n as u32 {
                if is_2_solvable_packed(rules, g, cp) {
                    return false;
                }
            }
            return true;
        } else if stab.pos_elems.len() == 1 {
            for g in 0..rules.n as u32 {
                if !stab.is_canon(rules, g) {
                    continue;
                }
                if is_2_solvable_packed(rules, g, cp) {
                    return false;
                }
            }
            return true;
        } else {
            for g in stab.orbit_reps(rules) {
                if is_2_solvable_packed(rules, g, cp) {
                    return false;
                }
            }
            return true;
        }
    }

    for &g in cands {
        if rules.is_2_solvable_by(g, cands) {
            return false;
        }
    }
    for g in stab.orbit_reps(rules) {
        if rules.is_2_solvable_by(g, cands) {
            return false;
        }
    }
    true
}

fn check_base2(rules: &Rules, cands: &[u32], hist_g: &[u32]) -> bool {
    if cands.len() <= 2 {
        return false;
    }
    let stab = VerifierStab::from_history(rules, hist_g);
    check_base2_with_stab(rules, cands, &stab)
}

fn check_base3(
    rules: &Rules,
    cap: &VerifierCap,
    cands: &[u32],
    hist_g: &[u32],
    hist_fbs: &[usize],
) -> bool {
    if cands.len() <= 2 {
        return false;
    }
    if cands.len() > cap.upper_bound(3, hist_fbs) {
        return true;
    }
    let m = rules.num_nonterm;
    let term = rules.term_idx;
    let ubs2: Vec<u32> = (0..m)
        .map(|r| cap.bucket_ub(2, hist_fbs, r) as u32)
        .collect();

    let stab = VerifierStab::from_history(rules, hist_g);
    let inline_filter = stab.is_trivial() || stab.pos_elems.len() == 1;
    let reps_vec = if inline_filter {
        Vec::new()
    } else {
        stab.orbit_reps(rules)
    };

    let cands_packed: Vec<u64> = if rules.use_packed {
        cands.iter().map(|&s| rules.packed[s as usize]).collect()
    } else {
        Vec::new()
    };

    let mut counts = vec![0u32; rules.fbs.len()];

    let guess_solves_3 = |g: u32, counts: &mut [u32]| -> bool {
        counts.fill(0);
        let mut max_nt = 0u32;
        if rules.use_packed {
            let gp = unsafe { *rules.packed.get_unchecked(g as usize) };
            let p = rules.p;
            let p1 = p + 1;
            let nmask = rules.nibble_mask;
            let fb_map = &rules.fb_map;
            for &sp in &cands_packed {
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                let c = unsafe { counts.get_unchecked_mut(idx) };
                *c += 1;
                if idx != term {
                    if *c > unsafe { *ubs2.get_unchecked(idx) } {
                        return false;
                    }
                    if *c > max_nt {
                        max_nt = *c;
                    }
                }
            }
        } else {
            for &s in cands {
                let idx = rules.fb_idx(g, s);
                counts[idx] += 1;
                if idx != term {
                    if counts[idx] > ubs2[idx] {
                        return false;
                    }
                    if counts[idx] > max_nt {
                        max_nt = counts[idx];
                    }
                }
            }
        }
        if max_nt <= 2 {
            return true;
        }
        let mut heavy: Vec<(u32, usize)> = (0..m)
            .filter(|&r| counts[r] >= 3)
            .map(|r| (counts[r], r))
            .collect();
        heavy.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        let ch_stab = stab.refine(rules, g);
        for &(_, r) in &heavy {
            let sub = rules.filter(g, r, cands);
            if check_base2_with_stab(rules, &sub, &ch_stab) {
                return false;
            }
        }
        true
    };

    if inline_filter {
        let trivial = stab.is_trivial();
        for g in 0..rules.n as u32 {
            if !trivial && !stab.is_canon(rules, g) {
                continue;
            }
            if guess_solves_3(g, &mut counts) {
                return false;
            }
        }
        true
    } else {
        for &g in &reps_vec {
            if guess_solves_3(g, &mut counts) {
                return false;
            }
        }
        true
    }
}

fn verify_stateless_leaf(
    rules: &Rules,
    cap: &VerifierCap,
    node: &CertNode,
    cands: &[u32],
    hist_g: &[u32],
    hist_fbs: &[usize],
    expected_depth: usize,
    vcounts: &VerifyCounts,
) -> Result<(), String> {
    if node.depth() != expected_depth {
        return Err(format!(
            "leaf depth mismatch: expected {}, got {}",
            expected_depth,
            node.depth()
        ));
    }
    match node {
        CertNode::Base0 { .. } => {
            if expected_depth != 0 || cands.is_empty() {
                return Err("BASE0 failed".into());
            }
            vcounts.base0.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        CertNode::Base1 { .. } => {
            if expected_depth != 1 || cands.len() < 2 {
                return Err(format!("BASE1 failed (d={}, |S|={})", expected_depth, cands.len()));
            }
            vcounts.base1.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        CertNode::Base2 { .. } => {
            if expected_depth != 2 || !check_base2(rules, cands, hist_g) {
                return Err(format!("BASE2 failed (d={}, |S|={})", expected_depth, cands.len()));
            }
            vcounts.base2.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        CertNode::Base3 { .. } => {
            if expected_depth != 3 || !check_base3(rules, cap, cands, hist_g, hist_fbs) {
                return Err(format!("BASE3 failed (d={}, |S|={})", expected_depth, cands.len()));
            }
            vcounts.base3.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        CertNode::Cap { .. } => {
            let ub = cap.upper_bound(expected_depth, hist_fbs);
            if cands.len() <= ub {
                return Err(format!(
                    "CAP failed: |S|={} <= ub={} at d={}",
                    cands.len(),
                    ub,
                    expected_depth
                ));
            }
            vcounts.cap.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        _ => unreachable!(),
    }
}

fn verify_lower(path: &str, threads: usize) -> Result<(), String> {
    let t0 = Instant::now();
    let bytes = fs::read(path).map_err(|e| format!("read error: {}", e))?;
    let sha = sha256_hex(&bytes);
    let text = String::from_utf8(bytes).map_err(|e| format!("utf8 error: {}", e))?;
    let mut lines = text.lines();

    if lines.next() != Some("AB_REFUTE_CERT v1") {
        return Err("missing header AB_REFUTE_CERT v1".into());
    }
    let p: usize = parse_kv(lines.next(), "P")?;
    let c: usize = parse_kv(lines.next(), "C")?;
    let depth: usize = parse_kv(lines.next(), "DEPTH")?;
    let root_id: usize = parse_kv(lines.next(), "ROOT")?;
    let num_nodes: usize = parse_kv(lines.next(), "NODES")?;

    let rules = Rules::new(p, c);
    let cap = VerifierCap::compute(&rules, threads);

    let mut nodes: Vec<CertNode> = Vec::with_capacity(num_nodes);
    for expected_id in 0..num_nodes {
        let line = lines
            .next()
            .ok_or_else(|| format!("unexpected EOF at node {}", expected_id))?;
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.len() < 3 {
            return Err(format!("malformed refute node line {}", expected_id));
        }
        let id: usize = toks[0].parse().map_err(|_| "bad node id")?;
        if id != expected_id {
            return Err(format!("expected node id {}, got {}", expected_id, id));
        }
        let nd: usize = toks[1].parse().map_err(|_| "bad node depth")?;
        let node = match toks[2] {
            "BASE0" => CertNode::Base0 { depth: nd },
            "BASE1" => CertNode::Base1 { depth: nd },
            "BASE2" => CertNode::Base2 { depth: nd },
            "BASE3" => CertNode::Base3 { depth: nd },
            "CAP" => CertNode::Cap { depth: nd },
            "BRANCH" => {
                if toks.len() < 4 {
                    return Err(format!("BRANCH missing count at node {}", id));
                }
                let nent: usize = toks[3].parse().map_err(|_| "bad branch count")?;
                if toks.len() != 4 + nent {
                    return Err(format!("BRANCH entry count mismatch at node {}", id));
                }
                let mut entries = Vec::with_capacity(nent);
                for &etok in &toks[4..] {
                    let (g_str, rest) = etok
                        .split_once('@')
                        .ok_or_else(|| format!("bad branch entry '{}'", etok))?;
                    let (fb_str, cid_str) = rest
                        .split_once("->")
                        .ok_or_else(|| format!("bad branch entry '{}'", etok))?;
                    let g = rules.parse_code(g_str)?;
                    let fb = rules.parse_fb(fb_str)?;
                    if fb == rules.term_idx {
                        return Err(format!("BRANCH node {} uses terminal reply", id));
                    }
                    let cid: usize = cid_str.parse().map_err(|_| "bad child id")?;
                    if cid >= id {
                        return Err(format!("non-DAG child {} >= {} at node {}", cid, id, id));
                    }
                    entries.push((g, fb, cid));
                }
                CertNode::Branch { depth: nd, entries }
            }
            "ISO" => {
                if toks.len() != 6 {
                    return Err(format!("ISO expects 3 args at node {}", id));
                }
                let target: usize = toks[3].parse().map_err(|_| "bad ISO target")?;
                if target >= id {
                    return Err(format!("non-DAG ISO target {} >= {}", target, id));
                }
                let sigma = parse_perm_csv(toks[4], c)?;
                let rho = parse_perm_csv(toks[5], p)?;
                CertNode::Iso {
                    depth: nd,
                    target,
                    sigma,
                    rho,
                }
            }
            other => return Err(format!("unknown rule '{}'", other)),
        };
        nodes.push(node);
    }
    if lines.next() != Some("END") {
        return Err("missing END footer".into());
    }
    if root_id >= num_nodes {
        return Err("root_id out of bounds".into());
    }

    let mut verified_sets: Vec<Option<(usize, Vec<u32>)>> = vec![None; num_nodes];
    let vcounts = VerifyCounts::default();

    fn verify_rec(
        rules: &Rules,
        cap: &VerifierCap,
        nodes: &[CertNode],
        node_id: usize,
        cands: &[u32],
        hist_g: &[u32],
        hist_fbs: &[usize],
        expected_depth: usize,
        verified_sets: &mut [Option<(usize, Vec<u32>)>],
        vcounts: &VerifyCounts,
        threads: usize,
    ) -> Result<(), String> {
        let node = &nodes[node_id];
        if node.is_stateless_leaf() {
            return verify_stateless_leaf(
                rules,
                cap,
                node,
                cands,
                hist_g,
                hist_fbs,
                expected_depth,
                vcounts,
            );
        }
        if node.depth() != expected_depth {
            return Err(format!(
                "node {} depth mismatch: expected {}, got {}",
                node_id,
                expected_depth,
                node.depth()
            ));
        }

        match node {
            CertNode::Iso {
                target,
                sigma,
                rho,
                ..
            } => {
                let (d_tgt, s_tgt) = verified_sets[*target].as_ref().ok_or_else(|| {
                    format!(
                        "ISO at node {} references unverified target {}",
                        node_id, target
                    )
                })?;
                if *d_tgt < expected_depth {
                    return Err(format!(
                        "ISO at node {} target depth {} < {}",
                        node_id, d_tgt, expected_depth
                    ));
                }
                // Apply tau = (sigma, rho) to current cands from scratch and check s_tgt ⊆ tau(cands)
                let mut img_flag = vec![false; rules.n];
                let mut buf = vec![0u8; rules.p];
                for &id in cands {
                    let cd = rules.code(id);
                    for j in 0..rules.p {
                        buf[rho[j] as usize] = sigma[cd[j] as usize];
                    }
                    let mapped = rules.code_to_id(&buf);
                    img_flag[mapped as usize] = true;
                }
                for &tid in s_tgt {
                    if !img_flag[tid as usize] {
                        return Err(format!(
                            "ISO at node {} failed subset check (missing id={})",
                            node_id, tid
                        ));
                    }
                }
                vcounts.iso.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }
            CertNode::Branch { entries, .. } => {
                if expected_depth == 0 {
                    return Err(format!("BRANCH at depth 0 (node {})", node_id));
                }
                vcounts.branch.fetch_add(1, Ordering::Relaxed);

                // 1. Compute Stab(H) from scratch and verify 100% orbit coverage of ALL P(c,p) guesses!
                let stab = VerifierStab::from_history(rules, hist_g);
                let mut covered = vec![false; rules.n];
                for &(g, _, _) in entries {
                    stab.mark_orbit(rules, g, &mut covered);
                }
                if let Some(uncov) = covered.iter().position(|&x| !x) {
                    return Err(format!(
                        "BRANCH node {} incomplete orbit coverage: guess id={} uncovered",
                        node_id, uncov
                    ));
                }

                // 2. Partition entries into stateless leaf children (can verify in parallel!)
                //    and non-leaf children (verified in exact deterministic order so ISO targets exist).
                let mut leaf_entries: Vec<(u32, usize, usize)> = Vec::new();
                let mut nonleaf_entries: Vec<(u32, usize, usize)> = Vec::new();
                for &ent in entries {
                    if nodes[ent.2].is_stateless_leaf() {
                        leaf_entries.push(ent);
                    } else {
                        nonleaf_entries.push(ent);
                    }
                }

                // Verify stateless leaf children in parallel if many
                if leaf_entries.len() >= 16 && threads > 1 {
                    let failed = AtomicBool::new(false);
                    let err_msg = std::sync::Mutex::new(None::<String>);
                    let nt = threads.min(leaf_entries.len());
                    let chunk_sz = (leaf_entries.len() + nt - 1) / nt;
                    thread::scope(|s| {
                        for chunk in leaf_entries.chunks(chunk_sz) {
                            let failed_ref = &failed;
                            let err_ref = &err_msg;
                            s.spawn(move || {
                                let mut ch_g = hist_g.to_vec();
                                ch_g.push(0);
                                let mut ch_fb = hist_fbs.to_vec();
                                ch_fb.push(0);
                                for &(g, fb, cid) in chunk {
                                    if failed_ref.load(Ordering::Relaxed) {
                                        break;
                                    }
                                    let sub = rules.filter(g, fb, cands);
                                    *ch_g.last_mut().unwrap() = g;
                                    *ch_fb.last_mut().unwrap() = fb;
                                    if let Err(e) = verify_stateless_leaf(
                                        rules,
                                        cap,
                                        &nodes[cid],
                                        &sub,
                                        &ch_g,
                                        &ch_fb,
                                        expected_depth - 1,
                                        vcounts,
                                    ) {
                                        *err_ref.lock().unwrap() = Some(e);
                                        failed_ref.store(true, Ordering::Relaxed);
                                        break;
                                    }
                                }
                            });
                        }
                    });
                    if failed.load(Ordering::Relaxed) {
                        return Err(err_msg.into_inner().unwrap().unwrap());
                    }
                } else {
                    let mut ch_g = hist_g.to_vec();
                    ch_g.push(0);
                    let mut ch_fb = hist_fbs.to_vec();
                    ch_fb.push(0);
                    for &(g, fb, cid) in &leaf_entries {
                        let sub = rules.filter(g, fb, cands);
                        *ch_g.last_mut().unwrap() = g;
                        *ch_fb.last_mut().unwrap() = fb;
                        verify_stateless_leaf(
                            rules,
                            cap,
                            &nodes[cid],
                            &sub,
                            &ch_g,
                            &ch_fb,
                            expected_depth - 1,
                            vcounts,
                        )?;
                    }
                }

                // Verify non-leaf children strictly in listed order
                let mut ch_g = hist_g.to_vec();
                ch_g.push(0);
                let mut ch_fb = hist_fbs.to_vec();
                ch_fb.push(0);
                for &(g, fb, cid) in &nonleaf_entries {
                    let sub = rules.filter(g, fb, cands);
                    *ch_g.last_mut().unwrap() = g;
                    *ch_fb.last_mut().unwrap() = fb;
                    verify_rec(
                        rules,
                        cap,
                        nodes,
                        cid,
                        &sub,
                        &ch_g,
                        &ch_fb,
                        expected_depth - 1,
                        verified_sets,
                        vcounts,
                        threads,
                    )?;
                }

                verified_sets[node_id] = Some((expected_depth, cands.to_vec()));
                Ok(())
            }
            _ => unreachable!(),
        }
    }

    let all_ids: Vec<u32> = (0..rules.n as u32).collect();
    verify_rec(
        &rules,
        &cap,
        &nodes,
        root_id,
        &all_ids,
        &[],
        &[],
        depth,
        &mut verified_sets,
        &vcounts,
        threads,
    )?;

    let elapsed = t0.elapsed().as_secs_f64();
    println!(
        "VERIFIED LOWER BOUND: AB({},{}) > {} (i.e. >= {}) | branch={} cap={} base3={} base2={} base1={} base0={} iso={} | time={:.3}s | sha256={}",
        p,
        c,
        depth,
        depth + 1,
        vcounts.branch.load(Ordering::Relaxed),
        vcounts.cap.load(Ordering::Relaxed),
        vcounts.base3.load(Ordering::Relaxed),
        vcounts.base2.load(Ordering::Relaxed),
        vcounts.base1.load(Ordering::Relaxed),
        vcounts.base0.load(Ordering::Relaxed),
        vcounts.iso.load(Ordering::Relaxed),
        elapsed,
        sha
    );
    Ok(())
}

fn parse_kv(line: Option<&str>, key: &str) -> Result<usize, String> {
    let l = line.ok_or_else(|| format!("missing header '{}'", key))?;
    let mut it = l.split_whitespace();
    if it.next() != Some(key) {
        return Err(format!("expected header '{}', got '{}'", key, l));
    }
    let val = it
        .next()
        .ok_or_else(|| format!("missing value for '{}'", key))?;
    val.parse().map_err(|_| format!("invalid integer for '{}'", key))
}

fn parse_perm_csv(tok: &str, len: usize) -> Result<Vec<u8>, String> {
    let parts: Vec<&str> = tok.split(',').collect();
    if parts.len() != len {
        return Err(format!("perm '{}' expected len {}", tok, len));
    }
    let mut out = Vec::with_capacity(len);
    let mut seen = vec![false; len];
    for p in parts {
        let v: usize = p.parse().map_err(|_| format!("bad perm elem '{}'", p))?;
        if v >= len || seen[v] {
            return Err(format!("invalid bijection '{}'", tok));
        }
        seen[v] = true;
        out.push(v as u8);
    }
    Ok(out)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage:");
        eprintln!("  ab-verifier verify-upper <strategy.cert>");
        eprintln!("  ab-verifier verify-lower <refute.cert> [--threads <T>]");
        std::process::exit(1);
    }
    let default_threads = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    let mut threads = default_threads;
    for i in 0..args.len() {
        if args[i] == "--threads" && i + 1 < args.len() {
            threads = args[i + 1].parse().expect("invalid --threads");
        }
    }

    let res = match args[1].as_str() {
        "verify-upper" => verify_upper(&args[2]),
        "verify-lower" => verify_lower(&args[2], threads),
        other => Err(format!("unknown subcommand '{}'", other)),
    };

    if let Err(e) = res {
        eprintln!("VERIFICATION FAILED: {}", e);
        std::process::exit(1);
    }
}
