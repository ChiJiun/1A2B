use crate::game::Game;

/// An element `tau = (sigma, rho)` of the symmetry group `S_c × S_p`.
///
/// Left action convention:
///   `tau(x)[rho[j]] = sigma[x[j]]`   for all `j in 0..p`
/// Equivalently:
///   `tau(x)[k] = sigma[x[rho_inv[k]]]`   for all `k in 0..p`.
///
/// Both `sigma` (bijection on `0..c`) and `rho` (bijection on `0..p`) preserve
/// exact positional matches `A` and common symbol counts `A + B`, hence preserve
/// `feedback(g, s)` for all legal `g, s`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Perm {
    pub sigma: Vec<u8>,
    pub rho: Vec<u8>,
}

impl Perm {
    pub fn identity(p: usize, c: usize) -> Self {
        Self {
            sigma: (0..c as u8).collect(),
            rho: (0..p as u8).collect(),
        }
    }

    pub fn is_valid(&self, p: usize, c: usize) -> bool {
        if self.sigma.len() != c || self.rho.len() != p {
            return false;
        }
        let mut seen_s = vec![false; c];
        for &v in &self.sigma {
            if (v as usize) >= c || seen_s[v as usize] {
                return false;
            }
            seen_s[v as usize] = true;
        }
        let mut seen_r = vec![false; p];
        for &v in &self.rho {
            if (v as usize) >= p || seen_r[v as usize] {
                return false;
            }
            seen_r[v as usize] = true;
        }
        true
    }

    pub fn inverse(&self) -> Self {
        let mut sigma_inv = vec![0u8; self.sigma.len()];
        for (i, &v) in self.sigma.iter().enumerate() {
            sigma_inv[v as usize] = i as u8;
        }
        let mut rho_inv = vec![0u8; self.rho.len()];
        for (i, &v) in self.rho.iter().enumerate() {
            rho_inv[v as usize] = i as u8;
        }
        Self {
            sigma: sigma_inv,
            rho: rho_inv,
        }
    }

    /// Composition `(self ∘ other)(x) = self(other(x))`.
    pub fn compose(&self, other: &Self) -> Self {
        let sigma = other.sigma.iter().map(|&v| self.sigma[v as usize]).collect();
        let rho = other.rho.iter().map(|&v| self.rho[v as usize]).collect();
        Self { sigma, rho }
    }

    #[inline]
    pub fn apply_code_into(&self, code: &[u8], out: &mut [u8]) {
        for (j, &sym) in code.iter().enumerate() {
            out[self.rho[j] as usize] = self.sigma[sym as usize];
        }
    }

    pub fn apply_code(&self, code: &[u8]) -> Vec<u8> {
        let mut out = vec![0u8; code.len()];
        self.apply_code_into(code, &mut out);
        out
    }

    #[inline]
    pub fn apply_id(&self, game: &Game, id: u32) -> u32 {
        let mut buf = [0u8; 16];
        let p = game.p;
        if p <= 16 {
            self.apply_code_into(game.code(id), &mut buf[..p]);
            game.code_to_id(&buf[..p])
        } else {
            let out = self.apply_code(game.code(id));
            game.code_to_id(&out)
        }
    }

    pub fn apply_set_sorted(&self, game: &Game, ids: &[u32]) -> Vec<u32> {
        let mut out: Vec<u32> = ids.iter().map(|&id| self.apply_id(game, id)).collect();
        out.sort_unstable();
        out
    }
}

/// One position-stabilizer element `rho in H_pos` together with the uniquely
/// forced symbol mapping `sigma_used` on all symbols appearing in the history.
#[derive(Clone, Debug)]
pub struct PosStabElem {
    pub rho: Vec<u8>,
    pub rho_inv: Vec<u8>,
    /// `0xFF` for unused symbols; otherwise forced image in `Used`.
    pub sigma_used: Vec<u8>,
}

/// Exact stabilizer `Stab(g_1, ..., g_t) = H_pos × Sym(Unused)` inside `S_c × S_p`.
#[derive(Clone, Debug)]
pub struct Stabilizer {
    pub p: usize,
    pub c: usize,
    pub is_full_group: bool,
    pub unused_syms: Vec<u8>,
    pub pos_elems: Vec<PosStabElem>,
}

#[derive(Clone, Copy, Debug)]
pub struct OrbitRep {
    pub rep: u32,
    pub size: u32,
}

impl Stabilizer {
    pub fn from_history(game: &Game, history_guesses: &[u32]) -> Self {
        let p = game.p;
        let c = game.c;
        if history_guesses.is_empty() {
            return Self {
                p,
                c,
                is_full_group: true,
                unused_syms: (0..c as u8).collect(),
                pos_elems: Vec::new(),
            };
        }

        let mut used_mask = vec![false; c];
        for &gid in history_guesses {
            for &sym in game.code(gid) {
                used_mask[sym as usize] = true;
            }
        }
        let unused_syms: Vec<u8> = (0..c as u8).filter(|&s| !used_mask[s as usize]).collect();

        // Enumerate all rho in S_p via Heap's/lexicographic recursion and keep those
        // inducing a consistent bijection on Used across all history guesses.
        let mut rho: Vec<u8> = (0..p as u8).collect();
        let mut pos_elems = Vec::new();
        let mut sigma_used = vec![0xFFu8; c];
        let mut img_used = vec![false; c];

        loop {
            sigma_used.fill(0xFF);
            img_used.fill(false);
            let mut ok = true;
            'check: for &gid in history_guesses {
                let code = game.code(gid);
                for j in 0..p {
                    let u = code[j] as usize;
                    let v = code[rho[j] as usize];
                    let cur = sigma_used[u];
                    if cur == 0xFF {
                        if img_used[v as usize] {
                            ok = false;
                            break 'check;
                        }
                        sigma_used[u] = v;
                        img_used[v as usize] = true;
                    } else if cur != v {
                        ok = false;
                        break 'check;
                    }
                }
            }

            if ok {
                let mut rho_inv = vec![0u8; p];
                for j in 0..p {
                    rho_inv[rho[j] as usize] = j as u8;
                }
                pos_elems.push(PosStabElem {
                    rho: rho.clone(),
                    rho_inv,
                    sigma_used: sigma_used.clone(),
                });
            }

            if !next_permutation(&mut rho) {
                break;
            }
        }

        Self {
            p,
            c,
            is_full_group: false,
            unused_syms,
            pos_elems,
        }
    }

    pub fn is_trivial(&self) -> bool {
        !self.is_full_group && self.pos_elems.len() == 1 && self.unused_syms.len() <= 1
    }

    /// Incrementally refine `Stab(H)` to `Stab(H ++ [g])` without re-enumerating `S_p`.
    pub fn refine(&self, game: &Game, gid: u32) -> Self {
        if self.is_full_group {
            return Self::from_history(game, &[gid]);
        }
        if self.is_trivial() {
            return self.clone();
        }
        let code = game.code(gid);
        let p = self.p;
        let c = self.c;

        // Fast path: H_pos is already {id} — just remove symbols of `code` from `unused_syms`!
        if self.pos_elems.len() == 1 {
            let mut su = self.pos_elems[0].sigma_used.clone();
            let mut changed = false;
            for &sym in code {
                if su[sym as usize] == 0xFF {
                    su[sym as usize] = sym;
                    changed = true;
                }
            }
            if !changed {
                return self.clone();
            }
            let unused_syms: Vec<u8> = self
                .unused_syms
                .iter()
                .copied()
                .filter(|&s| su[s as usize] == 0xFF)
                .collect();
            return Self {
                p,
                c,
                is_full_group: false,
                unused_syms,
                pos_elems: vec![PosStabElem {
                    rho: self.pos_elems[0].rho.clone(),
                    rho_inv: self.pos_elems[0].rho_inv.clone(),
                    sigma_used: su,
                }],
            };
        }

        // General refinement over existing pos_elems
        let mut new_elems = Vec::new();
        for elem in &self.pos_elems {
            let mut su = elem.sigma_used.clone();
            let mut img_used = vec![false; c];
            for &v in &su {
                if v != 0xFF {
                    img_used[v as usize] = true;
                }
            }
            let mut ok = true;
            for j in 0..p {
                let u = code[j] as usize;
                let v = code[elem.rho[j] as usize];
                let cur = su[u];
                if cur == 0xFF {
                    if img_used[v as usize] {
                        ok = false;
                        break;
                    }
                    su[u] = v;
                    img_used[v as usize] = true;
                } else if cur != v {
                    ok = false;
                    break;
                }
            }
            if ok {
                new_elems.push(PosStabElem {
                    rho: elem.rho.clone(),
                    rho_inv: elem.rho_inv.clone(),
                    sigma_used: su,
                });
            }
        }
        let su0 = &new_elems[0].sigma_used;
        let unused_syms: Vec<u8> = (0..c as u8).filter(|&s| su0[s as usize] == 0xFF).collect();
        Self {
            p,
            c,
            is_full_group: false,
            unused_syms,
            pos_elems: new_elems,
        }
    }

    pub fn order(&self) -> u128 {
        if self.is_full_group {
            factorial_u128(self.c) * factorial_u128(self.p)
        } else {
            (self.pos_elems.len() as u128) * factorial_u128(self.unused_syms.len())
        }
    }

    /// Check in O(|H_pos| * p) with early exit whether `gid` is the lexicographically
    /// smallest element in its `Stab(H)`-orbit.
    #[inline]
    pub fn is_canonical_guess(&self, game: &Game, gid: u32) -> bool {
        if self.is_full_group {
            return gid == 0;
        }
        let code = game.code(gid);
        let p = self.p;
        if self.pos_elems.len() == 1 {
            // Fast O(p) path for Sym(Unused) only: unused symbols appearing in `code`
            // must be a prefix of `self.unused_syms` in order of first appearance.
            if self.unused_syms.len() <= 1 {
                return true;
            }
            let sigma_used = &self.pos_elems[0].sigma_used;
            let mut next_u = 0usize;
            for &sym in code {
                if sigma_used[sym as usize] == 0xFF {
                    if sym != self.unused_syms[next_u] {
                        return false;
                    }
                    next_u += 1;
                }
            }
            return true;
        }

        for elem in &self.pos_elems {
            let mut next_u = 0usize;
            for k in 0..p {
                let u = code[elem.rho_inv[k] as usize] as usize;
                let mapped = elem.sigma_used[u];
                let val = if mapped != 0xFF {
                    mapped
                } else {
                    let v = self.unused_syms[next_u];
                    next_u += 1;
                    v
                };
                if val < code[k] {
                    return false;
                } else if val > code[k] {
                    break;
                }
            }
        }
        true
    }

    /// Compute the exact canonical (lex-smallest) orbit representative of `gid` under `Stab(H)`.
    pub fn canonical_guess(&self, game: &Game, gid: u32) -> u32 {
        if self.is_full_group {
            return 0;
        }
        let code = game.code(gid);
        let p = self.p;
        let mut best = [255u8; 16];
        let mut cand = [0u8; 16];
        assert!(p <= 16);

        for elem in &self.pos_elems {
            let mut next_u = 0usize;
            let mut cmp = 0i8; // -1 if cand < best, +1 if cand > best, 0 if equal so far
            for k in 0..p {
                let u = code[elem.rho_inv[k] as usize] as usize;
                let mapped = elem.sigma_used[u];
                let val = if mapped != 0xFF {
                    mapped
                } else {
                    let v = self.unused_syms[next_u];
                    next_u += 1;
                    v
                };
                cand[k] = val;
                if cmp == 0 {
                    if val < best[k] {
                        cmp = -1;
                    } else if val > best[k] {
                        cmp = 1;
                        break;
                    }
                }
            }
            if cmp == -1 {
                best[..p].copy_from_slice(&cand[..p]);
            }
        }
        game.code_to_id(&best[..p])
    }

    /// Return all canonical orbit representatives of `0..game.num_codes` under `Stab(H)`.
    pub fn orbit_reps(&self, game: &Game) -> Vec<u32> {
        if self.is_full_group {
            return vec![0];
        }
        if self.is_trivial() {
            return (0..game.num_codes as u32).collect();
        }
        let mut reps = Vec::new();
        for g in 0..game.num_codes as u32 {
            if self.is_canonical_guess(game, g) {
                reps.push(g);
            }
        }
        reps
    }

    /// Return all canonical orbit representatives together with exact orbit sizes.
    pub fn orbit_reps_with_sizes(&self, game: &Game) -> Vec<OrbitRep> {
        if self.is_full_group {
            return vec![OrbitRep {
                rep: 0,
                size: game.num_codes as u32,
            }];
        }
        if self.is_trivial() {
            return (0..game.num_codes as u32)
                .map(|g| OrbitRep { rep: g, size: 1 })
                .collect();
        }
        let mut counts = vec![0u32; game.num_codes];
        for g in 0..game.num_codes as u32 {
            let rep = self.canonical_guess(game, g);
            counts[rep as usize] += 1;
        }
        let mut out = Vec::new();
        for (rep, &sz) in counts.iter().enumerate() {
            if sz > 0 {
                out.push(OrbitRep {
                    rep: rep as u32,
                    size: sz,
                });
            }
        }
        out
    }

    /// Enumerate every distinct element of the `Stab(H)`-orbit of `gid` (for tests/verification).
    pub fn orbit_of(&self, game: &Game, gid: u32) -> Vec<u32> {
        if self.is_full_group {
            return (0..game.num_codes as u32).collect();
        }
        let p = self.p;
        let code = game.code(gid);
        let mut visited = vec![false; game.num_codes];
        let mut out = Vec::new();
        let mut u_perm = self.unused_syms.clone();
        let mut buf = vec![0u8; p];

        // Map each unused symbol in `code` to its index in `unused_syms`
        let mut unused_in_code = Vec::new();
        for &sym in code {
            if self.pos_elems[0].sigma_used[sym as usize] == 0xFF {
                unused_in_code.push(sym);
            }
        }

        // Generate all placements of `k = unused_in_code.len()` distinct symbols from `unused_syms`
        let k_u = unused_in_code.len();
        let mut chosen = vec![0u8; k_u];
        let mut used_flag = vec![false; self.unused_syms.len()];
        let mut placements: Vec<Vec<u8>> = Vec::new();
        gen_k_perms(&self.unused_syms, k_u, 0, &mut chosen, &mut used_flag, &mut placements);
        if placements.is_empty() {
            placements.push(Vec::new());
        }
        let _ = &mut u_perm;

        let mut sym_to_u_slot = vec![0xFFu8; self.c];
        for (slot, &sym) in unused_in_code.iter().enumerate() {
            sym_to_u_slot[sym as usize] = slot as u8;
        }

        for elem in &self.pos_elems {
            for pl in &placements {
                for j in 0..p {
                    let sym = code[j] as usize;
                    let mapped = elem.sigma_used[sym];
                    let img = if mapped != 0xFF {
                        mapped
                    } else {
                        pl[sym_to_u_slot[sym] as usize]
                    };
                    buf[elem.rho[j] as usize] = img;
                }
                let id = game.code_to_id(&buf);
                if !visited[id as usize] {
                    visited[id as usize] = true;
                    out.push(id);
                }
            }
        }
        out.sort_unstable();
        out
    }
}

/// Canonicalize a candidate set `ids` under `S_c × S_p` (exact for small/moderate sets,
/// always returning a sound `(canon_ids, tau)` such that `tau(ids) == canon_ids`).
pub fn canonicalize_candidate_set(game: &Game, ids: &[u32]) -> (Vec<u32>, Perm) {
    let p = game.p;
    let c = game.c;
    let n = ids.len();
    if n == 0 {
        return (Vec::new(), Perm::identity(p, c));
    }
    if n == 1 {
        let code = game.code(ids[0]);
        let tau = perm_sending_code_to_zero(p, c, code);
        return (vec![0], tau);
    }

    // For large sets, fall back cleanly to identity (still 100% sound for exact set memoization)
    // unless n <= 128 where full S_c x S_p canonicalization is microseconds.
    if n > 128 {
        let mut sorted = ids.to_vec();
        sorted.sort_unstable();
        return (sorted, Perm::identity(p, c));
    }

    // Compute symbol frequencies and position-symbol frequency matrix
    let mut sym_freq = vec![0u32; c];
    let mut pos_sym_freq = vec![vec![0u32; c]; p];
    for &id in ids {
        let code = game.code(id);
        for j in 0..p {
            let v = code[j] as usize;
            sym_freq[v] += 1;
            pos_sym_freq[j][v] += 1;
        }
    }

    // Position signatures: sorted frequency vector for each position
    let mut pos_sigs: Vec<Vec<u32>> = (0..p)
        .map(|j| {
            let mut v = pos_sym_freq[j].clone();
            v.sort_unstable();
            v
        })
        .collect();
    let mut target_pos_sigs = pos_sigs.clone();
    target_pos_sigs.sort();

    // Candidate position permutations rho such that target position k gets pos_sig == target_pos_sigs[k]
    let mut valid_rhos: Vec<Vec<u8>> = Vec::new();
    let mut rho_perm: Vec<u8> = (0..p as u8).collect();
    loop {
        // Under rho, old position j moves to new position rho[j], so new pos k comes from rho_inv[k]
        let mut ok = true;
        for j in 0..p {
            if pos_sigs[j] != target_pos_sigs[rho_perm[j] as usize] {
                ok = false;
                break;
            }
        }
        if ok {
            valid_rhos.push(rho_perm.clone());
        }
        if !next_permutation(&mut rho_perm) {
            break;
        }
    }
    let _ = &mut pos_sigs;

    // Anchor selection: codes with minimum invariant signature
    let mut best_sig: Option<Vec<(u32, u32)>> = None;
    let mut anchors: Vec<u32> = Vec::new();
    for &id in ids {
        let code = game.code(id);
        let mut sig: Vec<(u32, u32)> = (0..p)
            .map(|j| (sym_freq[code[j] as usize], pos_sym_freq[j][code[j] as usize]))
            .collect();
        sig.sort_unstable();
        match &best_sig {
            None => {
                best_sig = Some(sig);
                anchors.push(id);
            }
            Some(bs) => {
                if sig < *bs {
                    best_sig = Some(sig);
                    anchors.clear();
                    anchors.push(id);
                } else if sig == *bs {
                    anchors.push(id);
                }
            }
        }
    }

    // Guard total search budget so canonicalization never dominates runtime;
    // even if truncated on ultra-symmetric sets, we still pick a deterministic canonical form
    // or fall back to sorted ids if anchors * valid_rhos is huge.
    if anchors.len() * valid_rhos.len() > 256 {
        // Still cheap to canonicalize using anchor-0 + lex-smallest over valid_rhos if tiny,
        // or exact sorted ids for guaranteed consistency.
        let mut sorted = ids.to_vec();
        sorted.sort_unstable();
        return (sorted, Perm::identity(p, c));
    }

    let mut best_set: Option<Vec<u32>> = None;
    let mut best_perm: Option<Perm> = None;

    for &anchor_id in &anchors {
        let anchor = game.code(anchor_id);
        let mut in_anchor = vec![false; c];
        for &sym in anchor {
            in_anchor[sym as usize] = true;
        }
        let rem_syms: Vec<u8> = (0..c as u8).filter(|&s| !in_anchor[s as usize]).collect();

        for rho in &valid_rhos {
            let mut rho_inv = vec![0u8; p];
            for j in 0..p {
                rho_inv[rho[j] as usize] = j as u8;
            }
            // Anchor mapped to (0, 1, ..., p-1) fixes sigma on anchor symbols
            let mut base_sigma = vec![0xFFu8; c];
            for k in 0..p {
                let sym = anchor[rho_inv[k] as usize];
                base_sigma[sym as usize] = k as u8;
            }

            // Group remaining symbols by their signature vector under this fixed rho
            let mut rem_with_sig: Vec<(Vec<u32>, u8)> = rem_syms
                .iter()
                .map(|&u| {
                    let sig: Vec<u32> = (0..p)
                        .map(|k| pos_sym_freq[rho_inv[k] as usize][u as usize])
                        .collect();
                    (sig, u)
                })
                .collect();
            rem_with_sig.sort();

            // Collect tie groups
            let mut groups: Vec<Vec<u8>> = Vec::new();
            let mut i = 0;
            while i < rem_with_sig.len() {
                let mut j = i + 1;
                while j < rem_with_sig.len() && rem_with_sig[j].0 == rem_with_sig[i].0 {
                    j += 1;
                }
                let mut grp: Vec<u8> = rem_with_sig[i..j].iter().map(|x| x.1).collect();
                grp.sort_unstable();
                groups.push(grp);
                i = j;
            }

            // Product of factorials of tie groups
            let mut total_rem_perms: usize = 1;
            for g in &groups {
                total_rem_perms = total_rem_perms.saturating_mul(factorial_u128(g.len()) as usize);
            }
            if total_rem_perms > 24 {
                // Too symmetric among unused/tied symbols; skip full group enumeration
                // and fall back to exact sorted IDs for soundness/consistency.
                let mut sorted = ids.to_vec();
                sorted.sort_unstable();
                return (sorted, Perm::identity(p, c));
            }

            let mut group_perms: Vec<Vec<Vec<u8>>> = Vec::new();
            for grp in &groups {
                let mut perms = Vec::new();
                let mut gcur = grp.clone();
                loop {
                    perms.push(gcur.clone());
                    if !next_permutation(&mut gcur) {
                        break;
                    }
                }
                group_perms.push(perms);
            }

            // Iterate cartesian product of group_perms
            let mut indices = vec![0usize; group_perms.len()];
            loop {
                let mut sigma = base_sigma.clone();
                let mut next_val = p as u8;
                for (gi, &pi) in indices.iter().enumerate() {
                    for &u in &group_perms[gi][pi] {
                        sigma[u as usize] = next_val;
                        next_val += 1;
                    }
                }
                let perm = Perm {
                    sigma,
                    rho: rho.clone(),
                };
                let transformed = perm.apply_set_sorted(game, ids);
                match &best_set {
                    None => {
                        best_set = Some(transformed);
                        best_perm = Some(perm);
                    }
                    Some(bs) => {
                        if transformed < *bs {
                            best_set = Some(transformed);
                            best_perm = Some(perm);
                        }
                    }
                }

                // Increment odometer
                let mut pos = indices.len();
                while pos > 0 {
                    pos -= 1;
                    indices[pos] += 1;
                    if indices[pos] < group_perms[pos].len() {
                        break;
                    }
                    indices[pos] = 0;
                    if pos == 0 {
                        pos = usize::MAX;
                        break;
                    }
                }
                if indices.is_empty() || pos == usize::MAX {
                    break;
                }
            }
        }
    }

    (best_set.unwrap(), best_perm.unwrap())
}

pub fn perm_sending_code_to_zero(p: usize, c: usize, code: &[u8]) -> Perm {
    let mut sigma = vec![0xFFu8; c];
    for j in 0..p {
        sigma[code[j] as usize] = j as u8;
    }
    let mut next_val = p as u8;
    for sym in 0..c {
        if sigma[sym] == 0xFF {
            sigma[sym] = next_val;
            next_val += 1;
        }
    }
    Perm {
        sigma,
        rho: (0..p as u8).collect(),
    }
}

pub fn next_permutation<T: Ord>(arr: &mut [T]) -> bool {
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

pub fn factorial_u128(n: usize) -> u128 {
    let mut acc = 1u128;
    for i in 2..=n as u128 {
        acc *= i;
    }
    acc
}

fn gen_k_perms(
    items: &[u8],
    k: usize,
    depth: usize,
    cur: &mut [u8],
    used: &mut [bool],
    out: &mut Vec<Vec<u8>>,
) {
    if depth == k {
        out.push(cur.to_vec());
        return;
    }
    for i in 0..items.len() {
        if !used[i] {
            used[i] = true;
            cur[depth] = items[i];
            gen_k_perms(items, k, depth + 1, cur, used, out);
            used[i] = false;
        }
    }
}
