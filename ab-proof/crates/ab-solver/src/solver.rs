use crate::cert::{RefuteNode, StrategyNode};
use crate::stats::SearchStats;
use ab_core::{canonicalize_candidate_set, CapacityTable, Game, Perm, Stabilizer};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::{Duration, Instant};

const MAX_TT_ENTRIES: usize = 500_000;
const CANON_SIZE_LIMIT: usize = 128;

#[derive(Clone)]
struct UpperTtEntry {
    /// Largest depth proven IMPOSSIBLE for this canonical candidate set.
    max_impossible: usize,
    /// Smallest depth proven SOLVABLE along with a witness strategy (in canonical coordinates).
    solvable: Option<(usize, StrategyNode)>,
}

#[derive(Clone)]
struct LowerTtEntry {
    /// Smallest depth proven SOLVABLE.
    min_solvable: usize,
    /// Largest depth proven IMPOSSIBLE along with `(proof_in_stored_coords, perm_to_canon)`.
    /// Here `perm_to_canon` maps the stored set `S_stored` to the canonical key `K`.
    impossible: Option<(usize, Arc<RefuteNode>, Perm)>,
}

pub struct SolverConfig {
    pub num_threads: usize,
    /// Leaf depth for refutation certificates (`2` = expand down to BASE2; `3` = allow BASE3 leaves).
    pub refute_leaf_depth: usize,
    /// Optional branching cap for constructive upper-bound search at depth >= 3 (0 = unlimited exact).
    /// NEVER applied to lower-bound impossibility proofs.
    pub upper_beam: usize,
    /// Optional depth-specific beam overrides (Some(0) = unlimited exact at that depth; None = fallback to upper_beam).
    pub beam_d5: Option<usize>,
    pub beam_d4: Option<usize>,
    pub beam_d3: Option<usize>,
    /// Ordering heuristic for upper-bound search (`0` = minimax, `1` = cap-ratio, `2` = entropy/sum_sq, `3` = hybrid, `4` = worst-w, `5` = mix, `6` = cubic).
    pub upper_score_mode: u8,
    /// Parallelism mode inside `solve_upper_r1` (`0` = parallel over g2 orbits, `1` = parallel over r2 buckets, `2` = parallel over depth-5 sub-nodes).
    pub par_mode: u8,
    /// Optional limit on top g2 orbits tested in `solve_upper_r1` (0 = all surviving).
    pub max_g2: usize,
    /// Optional specific g2 guess ID to test in `solve_upper_r1`.
    pub only_g2: Option<u32>,
    /// Optional wall-clock timeout in seconds for upper-bound search.
    pub timeout_secs: Option<f64>,
    pub verbose: bool,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            num_threads: thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4),
            refute_leaf_depth: 3,
            upper_beam: 0,
            beam_d5: None,
            beam_d4: None,
            beam_d3: None,
            upper_score_mode: 0,
            par_mode: 0,
            max_g2: 0,
            only_g2: None,
            timeout_secs: None,
            verbose: true,
        }
    }
}

pub struct ExactSolver<'a> {
    pub game: &'a Game,
    pub cap: &'a CapacityTable,
    pub cfg: SolverConfig,
    pub stats: SearchStats,
    /// Sound bucket-level 5-move capacity upper bound `cap_5(C(g0, r))` for upper-bound pruning/scoring.
    cap5_bucket_ub: Vec<usize>,
    upper_tt: RwLock<HashMap<Vec<u32>, UpperTtEntry>>,
    lower_tt: RwLock<HashMap<Vec<u32>, LowerTtEntry>>,
}

impl<'a> ExactSolver<'a> {
    pub fn new(game: &'a Game, cap: &'a CapacityTable, cfg: SolverConfig) -> Self {
        let cap5_bucket_ub = compute_cap5_bucket_ub(game, cap);
        Self {
            game,
            cap,
            cfg,
            stats: SearchStats::default(),
            cap5_bucket_ub,
            upper_tt: RwLock::new(HashMap::new()),
            lower_tt: RwLock::new(HashMap::new()),
        }
    }

    #[inline]
    fn upper_bucket_ub(&self, child_depth: usize, hist_fbs: &[usize], new_fb: usize) -> usize {
        if child_depth == 5 {
            let mut ub = self.cap.cap5_global_ub.min(self.cap5_bucket_ub[new_fb]);
            for &r in hist_fbs {
                ub = ub.min(self.cap5_bucket_ub[r]);
            }
            ub
        } else {
            self.cap.bucket_upper_bound(child_depth, hist_fbs, new_fb)
        }
    }

    #[inline]
    fn upper_state_ub(&self, depth: usize, hist_fbs: &[usize]) -> usize {
        if depth == 5 {
            let mut ub = self.cap.cap5_global_ub;
            for &r in hist_fbs {
                ub = ub.min(self.cap5_bucket_ub[r]);
            }
            ub
        } else {
            self.cap.upper_bound(depth, hist_fbs)
        }
    }

    #[inline]
    fn beam_limit_for_depth(&self, depth: usize) -> usize {
        match depth {
            5 => self.cfg.beam_d5.unwrap_or(self.cfg.upper_beam),
            4 => self.cfg.beam_d4.unwrap_or(self.cfg.upper_beam),
            3 => self.cfg.beam_d3.unwrap_or(if self.cfg.upper_beam > 0 {
                self.cfg.upper_beam * 4
            } else {
                0
            }),
            _ => 0,
        }
    }

    #[inline]
    fn is_exact_below(&self, depth: usize) -> bool {
        match depth {
            0..=2 => true,
            3 => true, // depth 2 is always exact
            4 => self.beam_limit_for_depth(3) == 0,
            5 => self.beam_limit_for_depth(3) == 0 && self.beam_limit_for_depth(4) == 0,
            _ => {
                self.beam_limit_for_depth(3) == 0
                    && self.beam_limit_for_depth(4) == 0
                    && self.beam_limit_for_depth(5) == 0
            }
        }
    }

    #[inline]
    fn check_deadline(&self, deadline: Option<Instant>, abort: &AtomicBool) -> bool {
        if abort.load(Ordering::Relaxed) {
            return true;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                abort.store(true, Ordering::Relaxed);
                return true;
            }
        }
        false
    }

    #[inline]
    fn score_guess(
        &self,
        depth: usize,
        max_nt: u32,
        counts: &[u32],
        child_ubs: &[u32],
        g: u32,
    ) -> (u64, u32, u64, u64, u32) {
        let m = self.game.num_nonterm_fb;
        let term = self.game.terminal_fb_idx;
        let mut sum_sq = 0u64;
        let mut sum_cube = 0u64;
        let mut max_ratio_ppm = 0u64;
        let mut max_w = 0u64;
        let mut sum_w = 0u64;
        for r in 0..m {
            let c = counts[r] as u64;
            if c > 0 {
                let c2 = c.saturating_mul(c);
                sum_sq = sum_sq.saturating_add(c2);
                sum_cube = sum_cube.saturating_add(c2.saturating_mul(c));
                let ub = (child_ubs[r] as u64).max(1);
                let ratio = (c * 1_000_000) / ub;
                if ratio > max_ratio_ppm {
                    max_ratio_ppm = ratio;
                }
                let w = (c2 * 1024) / ub;
                if w > max_w {
                    max_w = w;
                }
                sum_w += w;
            }
        }
        let not_in_cands = if counts[term] > 0 { 0u64 } else { 1u64 };
        // At depth == 3, modes 5 (mix) and 6 (cubic) and 3 (hybrid) always prioritize minimax
        // because any single bucket > ~14 kills 2-solvability.
        if depth == 3 && self.cfg.upper_score_mode >= 3 {
            return (max_nt as u64, max_nt, sum_sq, not_in_cands, g);
        }
        let (primary, aux1, aux2) = match self.cfg.upper_score_mode {
            1 => (max_ratio_ppm, sum_sq, not_in_cands),
            2 => (sum_sq, sum_w, not_in_cands),
            3 => (max_w + sum_w / 4, sum_w, not_in_cands),
            4 => (max_w, sum_w, not_in_cands),
            5 => (sum_cube, sum_sq, max_w + sum_w / 4), // mix: carries all 4 metrics!
            6 => (sum_cube, sum_sq, not_in_cands),
            _ => (max_nt as u64, sum_sq, not_in_cands),
        };
        (primary, max_nt, aux1, aux2, g)
    }

    /// Sort & select top guesses (up to `lim`, 0 = all).
    /// For `upper_score_mode == 5` (`mix`) at `depth >= 4`, builds a deduplicated interleaved
    /// beam combining top guesses from: cubic, entropy (sum_sq), minimax (max_nt), and hybrid (cap-w).
    fn select_beam_guesses(
        &self,
        scored: &mut Vec<(u64, u32, u64, u64, u32)>,
        depth: usize,
        lim: usize,
    ) -> bool {
        if self.cfg.upper_score_mode == 5 && depth >= 4 && lim > 0 && scored.len() > lim {
            let mut by_cubic = scored.clone();
            by_cubic.sort_unstable_by_key(|x| (x.0, x.1, x.4));
            let mut by_ent = scored.clone();
            by_ent.sort_unstable_by_key(|x| (x.2, x.1, x.4));
            let mut by_mm = scored.clone();
            by_mm.sort_unstable_by_key(|x| (x.1, x.2, x.4));
            let mut by_hyb = scored.clone();
            by_hyb.sort_unstable_by_key(|x| (x.3, x.1, x.4));

            let mut out = Vec::with_capacity(lim);
            let mut idx = [0usize; 4];
            let lists = [&by_cubic, &by_ent, &by_mm, &by_hyb];
            let mut turn = 0usize;
            let mut stalled = 0usize;
            while out.len() < lim && stalled < 4 {
                let lst = lists[turn];
                let mut added = false;
                while idx[turn] < lst.len() {
                    let cand = lst[idx[turn]];
                    idx[turn] += 1;
                    if !out.iter().any(|x: &(u64, u32, u64, u64, u32)| x.4 == cand.4) {
                        out.push(cand);
                        added = true;
                        break;
                    }
                }
                if added {
                    stalled = 0;
                } else {
                    stalled += 1;
                }
                turn = (turn + 1) & 3;
            }
            *scored = out;
            return true;
        }
        scored.sort_unstable();
        if lim > 0 && scored.len() > lim {
            scored.truncate(lim);
            true
        } else {
            false
        }
    }

    /// Construct a depth-3 StrategyNode when every non-terminal bucket has size <= 2.
    fn build_depth3_from_le2_buckets(&self, g: u32, cands: &[u32]) -> StrategyNode {
        let term = self.game.terminal_fb_idx;
        let buckets = self.game.partition_buckets(g, cands);
        let mut children = Vec::new();
        for (fb_idx, b) in buckets.into_iter().enumerate() {
            if fb_idx == term || b.is_empty() {
                continue;
            }
            if b.len() == 1 {
                children.push((fb_idx, StrategyNode::leaf(b[0])));
            } else {
                debug_assert_eq!(b.len(), 2);
                children.push((fb_idx, self.build_depth2_strategy(b[0], &b)));
            }
        }
        StrategyNode { guess: g, children }
    }

    // =========================================================================
    // Fast helper primitives
    // =========================================================================

    /// Partition `cands` by `g` with early abort if any non-terminal bucket exceeds `ubs[r]`.
    /// Returns `Some(max_nonterm_bucket_size)` if all non-terminal buckets fit within `ubs`,
    /// or `None` immediately on the first violation.
    #[inline]
    fn partition_counts_bounded(
        &self,
        g: u32,
        cands: &[u32],
        ubs: &[u32],
        counts: &mut [u32],
    ) -> Option<u32> {
        counts.fill(0);
        let term = self.game.terminal_fb_idx;
        let mut max_nt = 0u32;

        if self.game.use_packed {
            let gp = self.game.packed[g as usize];
            let p = self.game.p;
            let p1 = p + 1;
            let nmask = self.game.nibble_mask;
            let fb_map = &self.game.fb_to_idx;
            let packed = &self.game.packed;
            for &s in cands {
                let sp = unsafe { *packed.get_unchecked(s as usize) };
                let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
                let diff = (gp ^ sp) >> 16;
                let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
                let exact = p - (nz.count_ones() as usize);
                let misplaced = common - exact;
                let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
                let c = unsafe { counts.get_unchecked_mut(idx) };
                *c += 1;
                if idx != term {
                    if *c > unsafe { *ubs.get_unchecked(idx) } {
                        return None;
                    }
                    if *c > max_nt {
                        max_nt = *c;
                    }
                }
            }
        } else {
            for &s in cands {
                let idx = self.game.feedback_idx(g, s);
                counts[idx] += 1;
                if idx != term {
                    if counts[idx] > ubs[idx] {
                        return None;
                    }
                    if counts[idx] > max_nt {
                        max_nt = counts[idx];
                    }
                }
            }
        }
        Some(max_nt)
    }

    /// Fast packed inner check: does guess `g` separate all candidates in `cands_packed`?
    #[inline(always)]
    fn is_2_solvable_by_packed(&self, g: u32, cands_packed: &[u64]) -> bool {
        let gp = unsafe { *self.game.packed.get_unchecked(g as usize) };
        let p = self.game.p;
        let p1 = p + 1;
        let nmask = self.game.nibble_mask;
        let fb_map = &self.game.fb_to_idx;
        let term = self.game.terminal_fb_idx;
        let mut seen_mask = 0u64;
        for &sp in cands_packed {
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
    }

    #[inline]
    fn partition_counts_bounded_packed(
        &self,
        g: u32,
        cands_packed: &[u64],
        ubs: &[u32],
        counts: &mut [u32],
    ) -> Option<u32> {
        counts.fill(0);
        let gp = unsafe { *self.game.packed.get_unchecked(g as usize) };
        let p = self.game.p;
        let p1 = p + 1;
        let nmask = self.game.nibble_mask;
        let fb_map = &self.game.fb_to_idx;
        let term = self.game.terminal_fb_idx;
        let mut max_nt = 0u32;
        for &sp in cands_packed {
            let common = ((gp & sp) & 0xFFFF).count_ones() as usize;
            let diff = (gp ^ sp) >> 16;
            let nz = (diff | (diff >> 1) | (diff >> 2) | (diff >> 3)) & nmask;
            let exact = p - (nz.count_ones() as usize);
            let misplaced = common - exact;
            let idx = unsafe { *fb_map.get_unchecked(exact * p1 + misplaced) as usize };
            let c = unsafe { counts.get_unchecked_mut(idx) };
            *c += 1;
            if idx != term {
                if *c > unsafe { *ubs.get_unchecked(idx) } {
                    return None;
                }
                if *c > max_nt {
                    max_nt = *c;
                }
            }
        }
        Some(max_nt)
    }

    /// Find a guess that solves `cands` in at most 2 moves using an optional precomputed stabilizer.
    pub fn find_2_solving_guess_with_stab(
        &self,
        cands: &[u32],
        stab: &Stabilizer,
        hist_fbs: &[usize],
    ) -> Option<u32> {
        self.stats.base2_checks.fetch_add(1, Ordering::Relaxed);
        let n = cands.len();
        if n == 0 {
            return Some(0);
        }
        if n <= 2 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return Some(cands[0]);
        }
        if n > self.cap.upper_bound(2, hist_fbs) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }

        if self.game.use_packed {
            let mut pk_buf = [0u64; 32];
            let cands_packed: &[u64] = if n <= 32 {
                for (i, &s) in cands.iter().enumerate() {
                    pk_buf[i] = unsafe { *self.game.packed.get_unchecked(s as usize) };
                }
                &pk_buf[..n]
            } else {
                // Fallback heap vec for unusually large cap2
                let v: Vec<u64> = cands.iter().map(|&s| self.game.packed[s as usize]).collect();
                for &g in cands {
                    if self.is_2_solvable_by_packed(g, &v) {
                        return Some(g);
                    }
                }
                for g in stab.orbit_reps(self.game) {
                    if self.is_2_solvable_by_packed(g, &v) {
                        return Some(g);
                    }
                }
                return None;
            };

            for &g in cands {
                if self.is_2_solvable_by_packed(g, cands_packed) {
                    return Some(g);
                }
            }
            if stab.is_trivial() {
                self.stats.add_sym(self.game.num_codes, self.game.num_codes);
                for g in 0..self.game.num_codes as u32 {
                    if self.is_2_solvable_by_packed(g, cands_packed) {
                        return Some(g);
                    }
                }
                return None;
            } else if stab.pos_elems.len() == 1 {
                let mut tested = 0usize;
                for g in 0..self.game.num_codes as u32 {
                    if !stab.is_canonical_guess(self.game, g) {
                        continue;
                    }
                    tested += 1;
                    if self.is_2_solvable_by_packed(g, cands_packed) {
                        self.stats.add_sym(self.game.num_codes, tested);
                        return Some(g);
                    }
                }
                self.stats.add_sym(self.game.num_codes, tested);
                return None;
            } else {
                let reps = stab.orbit_reps(self.game);
                self.stats.add_sym(self.game.num_codes, reps.len());
                for g in reps {
                    if self.is_2_solvable_by_packed(g, cands_packed) {
                        return Some(g);
                    }
                }
                return None;
            }
        }

        // General non-packed path
        for &g in cands {
            if self.game.is_2_solvable_by(g, cands) {
                return Some(g);
            }
        }
        let reps = stab.orbit_reps(self.game);
        self.stats.add_sym(self.game.num_codes, reps.len());
        for g in reps {
            if self.game.is_2_solvable_by(g, cands) {
                return Some(g);
            }
        }
        None
    }

    /// Find a guess that solves `cands` in at most 2 moves (all non-terminal buckets <= 1).
    /// Returns `Some(g)` if 2-solvable, `None` if 2-impossible.
    pub fn find_2_solving_guess(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
    ) -> Option<u32> {
        let stab = Stabilizer::from_history(self.game, hist_guesses);
        self.find_2_solving_guess_with_stab(cands, &stab, hist_fbs)
    }

    /// Construct a depth-2 StrategyNode given a verified 2-solving guess `g`.
    fn build_depth2_strategy(&self, g: u32, cands: &[u32]) -> StrategyNode {
        let term = self.game.terminal_fb_idx;
        let buckets = self.game.partition_buckets(g, cands);
        let mut children = Vec::new();
        for (fb_idx, b) in buckets.into_iter().enumerate() {
            if fb_idx == term || b.is_empty() {
                continue;
            }
            debug_assert_eq!(b.len(), 1);
            children.push((fb_idx, StrategyNode::leaf(b[0])));
        }
        StrategyNode { guess: g, children }
    }

    /// Exact check whether `cands` is 3-solvable (used for BASE3 leaf checks and depth-3 refutation).
    /// Returns `Some(g)` if 3-solvable, `None` if PROVEN 3-impossible.
    pub fn find_3_solving_guess(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        abort: Option<&AtomicBool>,
    ) -> Option<u32> {
        self.stats.base3_checks.fetch_add(1, Ordering::Relaxed);
        let n = cands.len();
        if n == 0 {
            return Some(0);
        }
        if n <= 2 {
            return Some(cands[0]);
        }
        if n > self.cap.upper_bound(3, hist_fbs) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }

        // Precompute sound cap_2 bucket upper bounds for every non-terminal feedback
        let m = self.game.num_nonterm_fb;
        let mut ubs2 = vec![0u32; self.game.feedbacks.len()];
        for r in 0..m {
            ubs2[r] = self.cap.bucket_upper_bound(2, hist_fbs, r) as u32;
        }
        let stab = Stabilizer::from_history(self.game, hist_guesses);
        let use_inline_filter = stab.is_trivial() || stab.pos_elems.len() == 1;
        let reps_vec: Vec<u32> = if use_inline_filter {
            Vec::new()
        } else {
            stab.orbit_reps(self.game)
        };

        let cands_packed: Vec<u64> = if self.game.use_packed {
            cands.iter().map(|&s| self.game.packed[s as usize]).collect()
        } else {
            Vec::new()
        };

        // Pass 1: filter all orbit reps by cap_2 bucket bounds (L1-resident packed scan)
        // and collect surviving guesses sorted by smallest worst-bucket first!
        let mut counts = vec![0u32; self.game.feedbacks.len()];
        let mut survivors: Vec<(u32, u32)> = Vec::new(); // (max_nt, g)
        let mut tested = 0usize;

        if use_inline_filter {
            let trivial = stab.is_trivial();
            for g in 0..self.game.num_codes as u32 {
                if let Some(ab) = abort {
                    if (g & 2047) == 0 && ab.load(Ordering::Relaxed) {
                        return None;
                    }
                }
                if !trivial && !stab.is_canonical_guess(self.game, g) {
                    continue;
                }
                tested += 1;
                let res = if self.game.use_packed {
                    self.partition_counts_bounded_packed(g, &cands_packed, &ubs2, &mut counts)
                } else {
                    self.partition_counts_bounded(g, cands, &ubs2, &mut counts)
                };
                match res {
                    Some(mx) if mx <= 2 => {
                        self.stats.add_sym(self.game.num_codes, tested);
                        return Some(g);
                    }
                    Some(mx) => survivors.push((mx, g)),
                    None => {
                        self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                    }
                }
            }
            self.stats.add_sym(self.game.num_codes, tested);
        } else {
            self.stats.add_sym(self.game.num_codes, reps_vec.len());
            for (i, &g) in reps_vec.iter().enumerate() {
                if let Some(ab) = abort {
                    if (i & 511) == 0 && ab.load(Ordering::Relaxed) {
                        return None;
                    }
                }
                let res = if self.game.use_packed {
                    self.partition_counts_bounded_packed(g, &cands_packed, &ubs2, &mut counts)
                } else {
                    self.partition_counts_bounded(g, cands, &ubs2, &mut counts)
                };
                match res {
                    Some(mx) if mx <= 2 => return Some(g),
                    Some(mx) => survivors.push((mx, g)),
                    None => {
                        self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                    }
                }
            }
        }

        // Sort survivors by smallest max_nt first so 3-solvable states succeed almost immediately!
        survivors.sort_unstable();

        let mut child_hist_fb = hist_fbs.to_vec();
        child_hist_fb.push(0);

        for (i, &(_, g)) in survivors.iter().enumerate() {
            if let Some(ab) = abort {
                if (i & 63) == 0 && ab.load(Ordering::Relaxed) {
                    return None;
                }
            }
            let buckets = self.game.partition_buckets(g, cands);
            let mut heavy_fbs: Vec<(usize, usize)> = (0..m)
                .filter(|&r| buckets[r].len() >= 3)
                .map(|r| (buckets[r].len(), r))
                .collect();
            heavy_fbs.sort_unstable_by(|a, b| b.0.cmp(&a.0));

            let child_stab = stab.refine(self.game, g);
            let mut all_ok = true;
            for &(_, r) in &heavy_fbs {
                *child_hist_fb.last_mut().unwrap() = r;
                if self
                    .find_2_solving_guess_with_stab(&buckets[r], &child_stab, &child_hist_fb)
                    .is_none()
                {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                return Some(g);
            }
        }
        None
    }

    // =========================================================================
    // UPPER BOUND: Exact Feasibility Search returning a Complete Strategy Tree
    // =========================================================================

    pub fn solve_upper(&self, depth: usize) -> Option<StrategyNode> {
        let n = self.game.num_codes;
        if depth == 0 {
            return None;
        }
        if n == 1 {
            return Some(StrategyNode::leaf(0));
        }
        if depth == 1 {
            return None;
        }
        if n > self.cap.upper_bound(depth, &[]) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }

        let all_ids: Vec<u32> = (0..n as u32).collect();
        if depth == 2 {
            // By root symmetry, g_0 = 0 is canonical
            if self.game.is_2_solvable_by(0, &all_ids) {
                return Some(self.build_depth2_strategy(0, &all_ids));
            }
            return None;
        }

        // Canonical first guess g_0 = 0 (Stab([]) = S_c x S_p is transitive on G)
        self.stats.add_sym(n, 1);
        let buckets = self.game.partition_buckets(0, &all_ids);
        let term = self.game.terminal_fb_idx;

        // Collect non-empty non-terminal branches, sorted largest first for parallel load balance
        let mut tasks: Vec<(usize, Vec<u32>)> = buckets
            .into_iter()
            .enumerate()
            .filter(|(fb, b)| *fb != term && !b.is_empty())
            .collect();
        tasks.sort_by(|a, b| b.1.len().cmp(&a.1.len()));

        // Quick root capacity feasibility check on all branches before spawning work
        for (fb, b) in &tasks {
            if b.len() > self.cap.upper_bound(depth - 1, &[*fb]) {
                self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
                return None;
            }
        }

        let deadline = self
            .cfg
            .timeout_secs
            .map(|secs| Instant::now() + Duration::from_secs_f64(secs));
        let stab0 = Stabilizer::from_history(self.game, &[0]);

        let abort = AtomicBool::new(false);
        let next_idx = AtomicUsize::new(0);
        let num_tasks = tasks.len();
        let results: Vec<RwLock<Option<StrategyNode>>> =
            (0..num_tasks).map(|_| RwLock::new(None)).collect();

        let num_threads = self.cfg.num_threads.max(1).min(num_tasks.max(1));
        thread::scope(|s| {
            for _ in 0..num_threads {
                let tasks_ref = &tasks;
                let results_ref = &results;
                let abort_ref = &abort;
                let next_ref = &next_idx;
                let stab0_ref = &stab0;
                s.spawn(move || loop {
                    if self.check_deadline(deadline, abort_ref) {
                        break;
                    }
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= num_tasks {
                        break;
                    }
                    let (fb, ref cands) = tasks_ref[idx];
                    let hist_g = vec![0u32];
                    let hist_fb = vec![fb];
                    match self.solve_upper_node(
                        cands,
                        &hist_g,
                        &hist_fb,
                        stab0_ref,
                        depth - 1,
                        abort_ref,
                        deadline,
                    ) {
                        Some(node) => {
                            if self.cfg.verbose {
                                eprintln!(
                                    "  [upper d={}] solved r1={} (|S1|={})",
                                    depth,
                                    self.game.feedbacks[fb],
                                    cands.len()
                                );
                            }
                            *results_ref[idx].write().unwrap() = Some(node);
                        }
                        None => {
                            if self.cfg.verbose && !abort_ref.load(Ordering::Relaxed) {
                                eprintln!(
                                    "  [upper d={}] FAILED r1={} (|S1|={})",
                                    depth,
                                    self.game.feedbacks[fb],
                                    cands.len()
                                );
                            }
                            abort_ref.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                });
            }
        });

        if abort.load(Ordering::Relaxed) {
            return None;
        }

        let mut children = Vec::with_capacity(num_tasks);
        for (idx, (fb, _)) in tasks.into_iter().enumerate() {
            let node = results[idx].write().unwrap().take()?;
            children.push((fb, node));
        }
        children.sort_by_key(|(fb, _)| *fb);
        Some(StrategyNode { guess: 0, children })
    }

    /// Solve ONLY the single root branch `C(g0=0, r1_fb_idx)` at remaining depth `depth - 1`.
    /// Parallelizes across `g2` orbits (`par_mode == 0`) or across `r2` buckets (`par_mode == 1`).
    pub fn solve_upper_r1(&self, depth: usize, r1_fb_idx: usize) -> Option<StrategyNode> {
        let rem = depth.checked_sub(1)?;
        let n = self.game.num_codes;
        let all_ids: Vec<u32> = (0..n as u32).collect();
        let cands = self.game.filter_candidates(0, r1_fb_idx, &all_ids);
        let s1_len = cands.len();

        if s1_len == 0 || rem == 0 {
            return None;
        }
        if s1_len == 1 {
            return Some(StrategyNode::leaf(cands[0]));
        }
        if rem == 1 {
            return None;
        }
        if s1_len > self.upper_state_ub(rem, &[r1_fb_idx]) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }

        let stab0 = Stabilizer::from_history(self.game, &[0]);
        let deadline = self
            .cfg
            .timeout_secs
            .map(|secs| Instant::now() + Duration::from_secs_f64(secs));

        if rem == 2 {
            let g = self.find_2_solving_guess_with_stab(&cands, &stab0, &[r1_fb_idx])?;
            return Some(self.build_depth2_strategy(g, &cands));
        }
        if (rem < 5 || self.cfg.num_threads <= 1)
            && self.cfg.only_g2.is_none()
            && self.cfg.max_g2 == 0
        {
            let abort = AtomicBool::new(false);
            return self.solve_upper_node(
                &cands,
                &[0u32],
                &[r1_fb_idx],
                &stab0,
                rem,
                &abort,
                deadline,
            );
        }

        let m = self.game.num_nonterm_fb;
        let term = self.game.terminal_fb_idx;
        let mut child_ubs = vec![0u32; self.game.feedbacks.len()];
        for r in 0..m {
            child_ubs[r] = self.upper_bucket_ub(rem - 1, &[r1_fb_idx], r) as u32;
        }

        let reps: Vec<u32> = if let Some(g2) = self.cfg.only_g2 {
            vec![g2]
        } else {
            let r = stab0.orbit_reps(self.game);
            self.stats.add_sym(self.game.num_codes, r.len());
            r
        };

        let mut scored: Vec<(u64, u32, u64, u64, u32)> = Vec::new();
        let mut counts = vec![0u32; self.game.feedbacks.len()];
        for g2 in reps {
            let max_nt = match self.partition_counts_bounded(g2, &cands, &child_ubs, &mut counts) {
                Some(mx) => mx,
                None => {
                    self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
            };
            if counts[term] == 0 && max_nt as usize == s1_len {
                self.stats.pruned_dominated.fetch_add(1, Ordering::Relaxed);
                continue;
            }
            if max_nt <= 1 {
                return Some(self.build_depth2_strategy(g2, &cands));
            }
            if rem >= 3 && max_nt <= 2 {
                return Some(self.build_depth3_from_le2_buckets(g2, &cands));
            }
            scored.push(self.score_guess(rem, max_nt, &counts, &child_ubs, g2));
        }

        self.select_beam_guesses(&mut scored, rem, self.cfg.max_g2);

        let effective_par = if self.cfg.par_mode == 2 {
            2
        } else if self.cfg.par_mode == 1 || self.cfg.only_g2.is_some() {
            1
        } else {
            0
        };
        if self.cfg.verbose {
            eprintln!(
                "  [only-r1 {} d={} rem={}] |S1|={}, surviving g2 orbits={}, par_mode={}, threads={}",
                self.game.feedbacks[r1_fb_idx],
                depth,
                rem,
                s1_len,
                scored.len(),
                match effective_par {
                    2 => "d5",
                    1 => "r2",
                    _ => "g2",
                },
                self.cfg.num_threads
            );
        }

        if effective_par == 2 {
            // Try each g2 in score order; process r2 buckets fail-first, parallelizing g3 inside depth-5 across all threads!
            let global_timeout = AtomicBool::new(false);
            for (rank, &(score, max_nt, _, _, g2)) in scored.iter().enumerate() {
                if self.check_deadline(deadline, &global_timeout) {
                    if self.cfg.verbose {
                        eprintln!("  [only-r1 {}] TIMEOUT reached", self.game.feedbacks[r1_fb_idx]);
                    }
                    return None;
                }
                let t_g2 = Instant::now();
                let buckets = self.game.partition_buckets(g2, &cands);
                let mut tasks: Vec<(u64, usize, usize)> = (0..m)
                    .filter(|&r2| !buckets[r2].is_empty())
                    .map(|r2| {
                        let sz = buckets[r2].len() as u64;
                        let ub = (child_ubs[r2] as u64).max(1);
                        let w = (sz * sz * 1024) / ub;
                        (w, buckets[r2].len(), r2)
                    })
                    .collect();
                tasks.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));

                let child_stab = stab0.refine(self.game, g2);
                if self.cfg.verbose {
                    eprintln!(
                        "  [g2 #{}/{}] {} (worst={}, score={}, {} r2-buckets)...",
                        rank + 1,
                        scored.len(),
                        self.game.format_code(g2),
                        max_nt,
                        score,
                        tasks.len()
                    );
                }

                let mut children = Vec::with_capacity(tasks.len());
                let mut all_ok = true;
                for &(_, sz2, r2) in &tasks {
                    if self.check_deadline(deadline, &global_timeout) {
                        all_ok = false;
                        break;
                    }
                    if sz2 == 1 {
                        children.push((r2, StrategyNode::leaf(buckets[r2][0])));
                        continue;
                    }
                    let t_r2 = Instant::now();
                    let hist_g = [0u32, g2];
                    let hist_fb = [r1_fb_idx, r2];
                    let res = if rem - 1 == 5 && sz2 >= 200 {
                        self.solve_upper_d5_parallel(
                            &buckets[r2],
                            &hist_g,
                            &hist_fb,
                            &child_stab,
                            deadline,
                        )
                    } else {
                        let local_abort = AtomicBool::new(false);
                        self.solve_upper_node(
                            &buckets[r2],
                            &hist_g,
                            &hist_fb,
                            &child_stab,
                            rem - 1,
                            &local_abort,
                            deadline,
                        )
                    };
                    match res {
                        Some(node) => {
                            if self.cfg.verbose && sz2 >= 400 {
                                eprintln!(
                                    "    [g2={}] solved r2={} (|S2|={}) via g3={} in {:.2}s",
                                    self.game.format_code(g2),
                                    self.game.feedbacks[r2],
                                    sz2,
                                    self.game.format_code(node.guess),
                                    t_r2.elapsed().as_secs_f64()
                                );
                            }
                            children.push((r2, node));
                        }
                        None => {
                            if self.cfg.verbose {
                                eprintln!(
                                    "    [g2={}] FAILED r2={} (|S2|={}) in {:.2}s",
                                    self.game.format_code(g2),
                                    self.game.feedbacks[r2],
                                    sz2,
                                    t_r2.elapsed().as_secs_f64()
                                );
                            }
                            all_ok = false;
                            break;
                        }
                    }
                }
                if all_ok {
                    children.sort_by_key(|(fb, _)| *fb);
                    if self.cfg.verbose {
                        eprintln!(
                            "  [only-r1 {}] SOLVED via g2={} in {:.2}s!",
                            self.game.feedbacks[r1_fb_idx],
                            self.game.format_code(g2),
                            t_g2.elapsed().as_secs_f64()
                        );
                    }
                    return Some(StrategyNode {
                        guess: g2,
                        children,
                    });
                }
            }
            None
        } else if effective_par == 1 {
            // Try each g2 in score order; parallelize its r2 buckets across all threads!
            let global_timeout = AtomicBool::new(false);
            for (rank, &(score, max_nt, _, _, g2)) in scored.iter().enumerate() {
                if self.check_deadline(deadline, &global_timeout) {
                    if self.cfg.verbose {
                        eprintln!("  [only-r1 {}] TIMEOUT reached", self.game.feedbacks[r1_fb_idx]);
                    }
                    return None;
                }
                let t_g2 = Instant::now();
                let buckets = self.game.partition_buckets(g2, &cands);
                let mut tasks: Vec<(u64, usize, usize)> = (0..m)
                    .filter(|&r2| !buckets[r2].is_empty())
                    .map(|r2| {
                        let sz = buckets[r2].len() as u64;
                        let ub = (child_ubs[r2] as u64).max(1);
                        let w = (sz * sz * 1024) / ub;
                        (w, buckets[r2].len(), r2)
                    })
                    .collect();
                tasks.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));

                let child_stab = stab0.refine(self.game, g2);
                let num_tasks = tasks.len();
                let g2_abort = AtomicBool::new(false);
                let next_idx = AtomicUsize::new(0);
                let results: Vec<RwLock<Option<StrategyNode>>> =
                    (0..num_tasks).map(|_| RwLock::new(None)).collect();
                let num_threads = self.cfg.num_threads.max(1).min(num_tasks.max(1));

                if self.cfg.verbose {
                    eprintln!(
                        "  [g2 #{}/{}] {} (worst={}, score={}, {} r2-buckets)...",
                        rank + 1,
                        scored.len(),
                        self.game.format_code(g2),
                        max_nt,
                        score,
                        num_tasks
                    );
                }

                thread::scope(|s| {
                    for _ in 0..num_threads {
                        let tasks_ref = &tasks;
                        let buckets_ref = &buckets;
                        let results_ref = &results;
                        let abort_ref = &g2_abort;
                        let next_ref = &next_idx;
                        let cstab_ref = &child_stab;
                        s.spawn(move || loop {
                            if self.check_deadline(deadline, abort_ref) {
                                break;
                            }
                            let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                            if idx >= num_tasks {
                                break;
                            }
                            let (_, sz2, r2) = tasks_ref[idx];
                            if sz2 == 1 {
                                *results_ref[idx].write().unwrap() =
                                    Some(StrategyNode::leaf(buckets_ref[r2][0]));
                                continue;
                            }
                            let t_r2 = Instant::now();
                            let hist_g = [0u32, g2];
                            let hist_fb = [r1_fb_idx, r2];
                            match self.solve_upper_node(
                                &buckets_ref[r2],
                                &hist_g,
                                &hist_fb,
                                cstab_ref,
                                rem - 1,
                                abort_ref,
                                deadline,
                            ) {
                                Some(node) => {
                                    if self.cfg.verbose && sz2 >= 500 {
                                        eprintln!(
                                            "    [g2={}] solved r2={} (|S2|={}) in {:.2}s",
                                            self.game.format_code(g2),
                                            self.game.feedbacks[r2],
                                            sz2,
                                            t_r2.elapsed().as_secs_f64()
                                        );
                                    }
                                    *results_ref[idx].write().unwrap() = Some(node);
                                }
                                None => {
                                    if self.cfg.verbose && !abort_ref.load(Ordering::Relaxed) {
                                        eprintln!(
                                            "    [g2={}] FAILED r2={} (|S2|={}) in {:.2}s",
                                            self.game.format_code(g2),
                                            self.game.feedbacks[r2],
                                            sz2,
                                            t_r2.elapsed().as_secs_f64()
                                        );
                                    }
                                    abort_ref.store(true, Ordering::Relaxed);
                                    break;
                                }
                            }
                        });
                    }
                });

                if !g2_abort.load(Ordering::Relaxed) {
                    let mut children = Vec::with_capacity(num_tasks);
                    let mut complete = true;
                    for (idx, &(_, _, r2)) in tasks.iter().enumerate() {
                        if let Some(node) = results[idx].write().unwrap().take() {
                            children.push((r2, node));
                        } else {
                            complete = false;
                            break;
                        }
                    }
                    if complete {
                        children.sort_by_key(|(fb, _)| *fb);
                        if self.cfg.verbose {
                            eprintln!(
                                "  [only-r1 {}] SOLVED via g2={} in {:.2}s!",
                                self.game.feedbacks[r1_fb_idx],
                                self.game.format_code(g2),
                                t_g2.elapsed().as_secs_f64()
                            );
                        }
                        return Some(StrategyNode {
                            guess: g2,
                            children,
                        });
                    }
                }
            }
            None
        } else {
            // Parallel across g2 orbits! First g2 to solve all its r2 buckets wins and cancels others!
            let found_or_timeout = AtomicBool::new(false);
            let next_idx = AtomicUsize::new(0);
            let winner: Mutex<Option<StrategyNode>> = Mutex::new(None);
            let num_g2 = scored.len();
            let num_threads = self.cfg.num_threads.max(1).min(num_g2.max(1));

            thread::scope(|s| {
                for _ in 0..num_threads {
                    let scored_ref = &scored;
                    let cands_ref = &cands;
                    let child_ubs_ref = &child_ubs;
                    let stab0_ref = &stab0;
                    let abort_ref = &found_or_timeout;
                    let next_ref = &next_idx;
                    let winner_ref = &winner;
                    s.spawn(move || loop {
                        if self.check_deadline(deadline, abort_ref) {
                            break;
                        }
                        let rank = next_ref.fetch_add(1, Ordering::Relaxed);
                        if rank >= num_g2 {
                            break;
                        }
                        let (score, max_nt, _, _, g2) = scored_ref[rank];
                        let t_g2 = Instant::now();
                        let buckets = self.game.partition_buckets(g2, cands_ref);
                        let mut order: Vec<(u64, usize, usize)> = (0..m)
                            .filter(|&r2| !buckets[r2].is_empty())
                            .map(|r2| {
                                let sz = buckets[r2].len() as u64;
                                let ub = (child_ubs_ref[r2] as u64).max(1);
                                let w = (sz * sz * 1024) / ub;
                                (w, buckets[r2].len(), r2)
                            })
                            .collect();
                        order.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));

                        let child_stab = stab0_ref.refine(self.game, g2);
                        let hist_g = [0u32, g2];
                        let mut hist_fb = [r1_fb_idx, 0];
                        let mut children = Vec::with_capacity(order.len());
                        let mut all_ok = true;
                        let mut failed_r2 = 0usize;
                        let mut failed_sz = 0usize;

                        for (_, sz2, r2) in order {
                            if self.check_deadline(deadline, abort_ref) {
                                all_ok = false;
                                break;
                            }
                            if sz2 == 1 {
                                children.push((r2, StrategyNode::leaf(buckets[r2][0])));
                                continue;
                            }
                            hist_fb[1] = r2;
                            match self.solve_upper_node(
                                &buckets[r2],
                                &hist_g,
                                &hist_fb,
                                &child_stab,
                                rem - 1,
                                abort_ref,
                                deadline,
                            ) {
                                Some(ch) => children.push((r2, ch)),
                                None => {
                                    all_ok = false;
                                    failed_r2 = r2;
                                    failed_sz = sz2;
                                    break;
                                }
                            }
                        }

                        if all_ok {
                            children.sort_by_key(|(fb, _)| *fb);
                            let strat = StrategyNode {
                                guess: g2,
                                children,
                            };
                            let mut guard = winner_ref.lock().unwrap();
                            if guard.is_none() {
                                if self.cfg.verbose {
                                    eprintln!(
                                        "  [only-r1 {}] SOLVED via g2 #{}/{} {} (worst={}, score={}) in {:.2}s!",
                                        self.game.feedbacks[r1_fb_idx],
                                        rank + 1,
                                        num_g2,
                                        self.game.format_code(g2),
                                        max_nt,
                                        score,
                                        t_g2.elapsed().as_secs_f64()
                                    );
                                }
                                *guard = Some(strat);
                                abort_ref.store(true, Ordering::Relaxed);
                            }
                            break;
                        } else if self.cfg.verbose && !abort_ref.load(Ordering::Relaxed) {
                            eprintln!(
                                "  [g2 #{}/{}] {} (worst={}) failed at r2={} (|S2|={}) in {:.2}s",
                                rank + 1,
                                num_g2,
                                self.game.format_code(g2),
                                max_nt,
                                self.game.feedbacks[failed_r2],
                                failed_sz,
                                t_g2.elapsed().as_secs_f64()
                            );
                        }
                    });
                }
            });

            winner.into_inner().unwrap()
        }
    }

    /// Parallel depth-5 solver: spreads the candidate `g3` beam across all threads,
    /// returning as soon as ANY `g3` solves all of its `r3` buckets in 4 moves!
    fn solve_upper_d5_parallel(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        stab: &Stabilizer,
        deadline: Option<Instant>,
    ) -> Option<StrategyNode> {
        let depth = 5usize;
        let n = cands.len();
        if n == 0 {
            return None;
        }
        if n == 1 {
            return Some(StrategyNode::leaf(cands[0]));
        }
        if n > self.upper_state_ub(depth, hist_fbs) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        self.stats.states_explored.fetch_add(1, Ordering::Relaxed);

        let m = self.game.num_nonterm_fb;
        let term = self.game.terminal_fb_idx;
        let mut child_ubs = vec![0u32; self.game.feedbacks.len()];
        for r in 0..m {
            child_ubs[r] = self.upper_bucket_ub(depth - 1, hist_fbs, r) as u32;
        }

        let cands_packed: Vec<u64> = if self.game.use_packed {
            cands.iter().map(|&s| self.game.packed[s as usize]).collect()
        } else {
            Vec::new()
        };

        let reps: Vec<u32> = if stab.is_trivial() {
            (0..self.game.num_codes as u32).collect()
        } else {
            stab.orbit_reps(self.game)
        };
        self.stats.add_sym(self.game.num_codes, reps.len());

        // Parallel scoring of g3 candidates across threads when reps is large
        let num_threads = self.cfg.num_threads.max(1);
        let chunk_sz = (reps.len() + num_threads - 1) / num_threads;
        let quick_win: Mutex<Option<StrategyNode>> = Mutex::new(None);
        let found_quick = AtomicBool::new(false);

        let mut scored: Vec<(u64, u32, u64, u64, u32)> = thread::scope(|s| {
            let mut handles = Vec::new();
            for chunk in reps.chunks(chunk_sz.max(1)) {
                let cands_pk_ref = &cands_packed;
                let child_ubs_ref = &child_ubs;
                let found_ref = &found_quick;
                let win_ref = &quick_win;
                handles.push(s.spawn(move || {
                    let mut local = Vec::new();
                    let mut counts = vec![0u32; self.game.feedbacks.len()];
                    for (i, &g) in chunk.iter().enumerate() {
                        if (i & 255) == 0 && self.check_deadline(deadline, found_ref) {
                            break;
                        }
                        let max_nt = if self.game.use_packed {
                            self.partition_counts_bounded_packed(g, cands_pk_ref, child_ubs_ref, &mut counts)
                        } else {
                            self.partition_counts_bounded(g, cands, child_ubs_ref, &mut counts)
                        };
                        let max_nt = match max_nt {
                            Some(mx) => mx,
                            None => {
                                self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                                continue;
                            }
                        };
                        if counts[term] == 0 && max_nt as usize == n {
                            self.stats.pruned_dominated.fetch_add(1, Ordering::Relaxed);
                            continue;
                        }
                        if max_nt <= 1 {
                            let mut guard = win_ref.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some(self.build_depth2_strategy(g, cands));
                                found_ref.store(true, Ordering::Relaxed);
                            }
                            break;
                        }
                        if max_nt <= 2 {
                            let mut guard = win_ref.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some(self.build_depth3_from_le2_buckets(g, cands));
                                found_ref.store(true, Ordering::Relaxed);
                            }
                            break;
                        }
                        local.push(self.score_guess(depth, max_nt, &counts, child_ubs_ref, g));
                    }
                    local
                }));
            }
            let mut all = Vec::new();
            for h in handles {
                all.extend(h.join().unwrap());
            }
            all
        });

        if let Some(w) = quick_win.into_inner().unwrap() {
            return Some(w);
        }
        if found_quick.load(Ordering::Relaxed) {
            return None;
        }

        let lim = self.beam_limit_for_depth(depth);
        self.select_beam_guesses(&mut scored, depth, lim);

        let abort = AtomicBool::new(false);
        let next_idx = AtomicUsize::new(0);
        let winner: Mutex<Option<StrategyNode>> = Mutex::new(None);
        let num_g3 = scored.len();
        let workers = self.cfg.num_threads.max(1).min(num_g3.max(1));

        thread::scope(|s| {
            for _ in 0..workers {
                let scored_ref = &scored;
                let child_ubs_ref = &child_ubs;
                let abort_ref = &abort;
                let next_ref = &next_idx;
                let winner_ref = &winner;
                s.spawn(move || loop {
                    if self.check_deadline(deadline, abort_ref) {
                        break;
                    }
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= num_g3 {
                        break;
                    }
                    let (_, _, _, _, g3) = scored_ref[idx];
                    let buckets = self.game.partition_buckets(g3, cands);
                    let mut order: Vec<(u64, usize, usize)> = (0..m)
                        .filter(|&r| !buckets[r].is_empty())
                        .map(|r| {
                            let sz = buckets[r].len() as u64;
                            let ub = (child_ubs_ref[r] as u64).max(1);
                            let w = (sz * sz * 1024) / ub;
                            (w, buckets[r].len(), r)
                        })
                        .collect();
                    order.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));

                    let mut next_g = hist_guesses.to_vec();
                    next_g.push(g3);
                    let mut next_fb = hist_fbs.to_vec();
                    next_fb.push(0);
                    let child_stab = stab.refine(self.game, g3);

                    let mut children = Vec::with_capacity(order.len());
                    let mut all_ok = true;
                    for (_, sz_r, r3) in order {
                        if self.check_deadline(deadline, abort_ref) {
                            all_ok = false;
                            break;
                        }
                        if sz_r == 1 {
                            children.push((r3, StrategyNode::leaf(buckets[r3][0])));
                            continue;
                        }
                        *next_fb.last_mut().unwrap() = r3;
                        match self.solve_upper_node(
                            &buckets[r3],
                            &next_g,
                            &next_fb,
                            &child_stab,
                            depth - 1,
                            abort_ref,
                            deadline,
                        ) {
                            Some(ch) => children.push((r3, ch)),
                            None => {
                                all_ok = false;
                                break;
                            }
                        }
                    }
                    if all_ok {
                        children.sort_by_key(|(fb, _)| *fb);
                        let mut guard = winner_ref.lock().unwrap();
                        if guard.is_none() {
                            *guard = Some(StrategyNode {
                                guess: g3,
                                children,
                            });
                            abort_ref.store(true, Ordering::Relaxed);
                        }
                        break;
                    }
                });
            }
        });

        winner.into_inner().unwrap()
    }

    fn solve_upper_node(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        stab: &Stabilizer,
        depth: usize,
        abort: &AtomicBool,
        deadline: Option<Instant>,
    ) -> Option<StrategyNode> {
        if self.check_deadline(deadline, abort) {
            return None;
        }
        self.stats.states_explored.fetch_add(1, Ordering::Relaxed);

        let n = cands.len();
        if n == 0 {
            return None;
        }
        if depth == 0 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        if n == 1 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return Some(StrategyNode::leaf(cands[0]));
        }
        if depth == 1 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        if n > self.cap.info_bound.get(depth).copied().unwrap_or(usize::MAX) {
            self.stats.pruned_info_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        if n > self.upper_state_ub(depth, hist_fbs) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return None;
        }
        if depth == 2 {
            let g = self.find_2_solving_guess_with_stab(cands, stab, hist_fbs)?;
            return Some(self.build_depth2_strategy(g, cands));
        }

        // Canonical-state memoization lookup (only when n <= CANON_SIZE_LIMIT)
        let canon_entry: Option<(Vec<u32>, Perm)> = if n <= CANON_SIZE_LIMIT {
            let (canon_key, perm_to_canon) = canonicalize_candidate_set(self.game, cands);
            {
                let tt = self.upper_tt.read().unwrap();
                if let Some(entry) = tt.get(&canon_key) {
                    if entry.max_impossible >= depth {
                        self.stats.memo_hits.fetch_add(1, Ordering::Relaxed);
                        return None;
                    }
                    if let Some((d_sol, ref strat)) = entry.solvable {
                        if d_sol <= depth {
                            self.stats.memo_hits.fetch_add(1, Ordering::Relaxed);
                            return Some(strat.map_perm(self.game, &perm_to_canon.inverse()));
                        }
                    }
                }
            }
            self.stats.memo_misses.fetch_add(1, Ordering::Relaxed);
            Some((canon_key, perm_to_canon))
        } else {
            None
        };

        // Precompute child bucket capacity bounds
        let m = self.game.num_nonterm_fb;
        let term = self.game.terminal_fb_idx;
        let mut child_ubs = vec![0u32; self.game.feedbacks.len()];
        for r in 0..m {
            child_ubs[r] = self.upper_bucket_ub(depth - 1, hist_fbs, r) as u32;
        }

        // Pre-pack candidates into L1-resident slice for fast inner scan
        let cands_packed: Vec<u64> = if self.game.use_packed {
            cands.iter().map(|&s| self.game.packed[s as usize]).collect()
        } else {
            Vec::new()
        };

        let use_inline_filter = stab.is_trivial() || stab.pos_elems.len() == 1;
        let reps_vec: Vec<u32> = if use_inline_filter {
            Vec::new()
        } else {
            stab.orbit_reps(self.game)
        };

        // Score & soundly filter guesses using bucket capacity bounds + uninformative elimination
        let mut scored: Vec<(u64, u32, u64, u64, u32)> = Vec::new();
        let mut counts = vec![0u32; self.game.feedbacks.len()];
        let mut tested = 0usize;

        if use_inline_filter {
            let trivial = stab.is_trivial();
            for g in 0..self.game.num_codes as u32 {
                if (g & 2047) == 0 && self.check_deadline(deadline, abort) {
                    return None;
                }
                if !trivial && !stab.is_canonical_guess(self.game, g) {
                    continue;
                }
                tested += 1;
                let max_nt = if self.game.use_packed {
                    self.partition_counts_bounded_packed(g, &cands_packed, &child_ubs, &mut counts)
                } else {
                    self.partition_counts_bounded(g, cands, &child_ubs, &mut counts)
                };
                let max_nt = match max_nt {
                    Some(mx) => mx,
                    None => {
                        self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                };
                if counts[term] == 0 && max_nt as usize == n {
                    self.stats.pruned_dominated.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
                if max_nt <= 1 {
                    self.stats.add_sym(self.game.num_codes, tested);
                    let strat = self.build_depth2_strategy(g, cands);
                    if let Some((ck, ptc)) = canon_entry {
                        self.store_upper_solvable(ck, depth, &strat, &ptc);
                    }
                    return Some(strat);
                }
                if max_nt <= 2 {
                    self.stats.add_sym(self.game.num_codes, tested);
                    let strat = self.build_depth3_from_le2_buckets(g, cands);
                    if let Some((ck, ptc)) = canon_entry {
                        self.store_upper_solvable(ck, depth, &strat, &ptc);
                    }
                    return Some(strat);
                }
                scored.push(self.score_guess(depth, max_nt, &counts, &child_ubs, g));
            }
            self.stats.add_sym(self.game.num_codes, tested);
        } else {
            self.stats.add_sym(self.game.num_codes, reps_vec.len());
            for (i, &g) in reps_vec.iter().enumerate() {
                if (i & 511) == 0 && self.check_deadline(deadline, abort) {
                    return None;
                }
                let max_nt = if self.game.use_packed {
                    self.partition_counts_bounded_packed(g, &cands_packed, &child_ubs, &mut counts)
                } else {
                    self.partition_counts_bounded(g, cands, &child_ubs, &mut counts)
                };
                let max_nt = match max_nt {
                    Some(mx) => mx,
                    None => {
                        self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                };
                if counts[term] == 0 && max_nt as usize == n {
                    self.stats.pruned_dominated.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
                if max_nt <= 1 {
                    let strat = self.build_depth2_strategy(g, cands);
                    if let Some((ck, ptc)) = canon_entry {
                        self.store_upper_solvable(ck, depth, &strat, &ptc);
                    }
                    return Some(strat);
                }
                if max_nt <= 2 {
                    let strat = self.build_depth3_from_le2_buckets(g, cands);
                    if let Some((ck, ptc)) = canon_entry {
                        self.store_upper_solvable(ck, depth, &strat, &ptc);
                    }
                    return Some(strat);
                }
                scored.push(self.score_guess(depth, max_nt, &counts, &child_ubs, g));
            }
        }

        let lim = self.beam_limit_for_depth(depth);
        let truncated = self.select_beam_guesses(&mut scored, depth, lim);

        let mut next_hist_fb = hist_fbs.to_vec();
        next_hist_fb.push(0);

        // Fast specialized depth == 3 path: refine child_stab once per g and solve depth-2 directly!
        if depth == 3 {
            for &(_, _, _, _, g) in &scored {
                if self.check_deadline(deadline, abort) {
                    return None;
                }
                let buckets = self.game.partition_buckets(g, cands);
                let mut heavy_fbs: Vec<(usize, usize)> = (0..m)
                    .filter(|&r| buckets[r].len() >= 3)
                    .map(|r| (buckets[r].len(), r))
                    .collect();
                heavy_fbs.sort_unstable_by(|a, b| b.0.cmp(&a.0));

                let child_stab = stab.refine(self.game, g);
                let mut heavy_guesses: Vec<(usize, u32)> = Vec::with_capacity(heavy_fbs.len());
                let mut all_ok = true;
                for &(_, r) in &heavy_fbs {
                    *next_hist_fb.last_mut().unwrap() = r;
                    match self.find_2_solving_guess_with_stab(&buckets[r], &child_stab, &next_hist_fb)
                    {
                        Some(g2) => heavy_guesses.push((r, g2)),
                        None => {
                            all_ok = false;
                            break;
                        }
                    }
                }
                if all_ok {
                    let mut children = Vec::new();
                    for r in 0..m {
                        let b = &buckets[r];
                        if b.is_empty() {
                            continue;
                        }
                        if b.len() == 1 {
                            children.push((r, StrategyNode::leaf(b[0])));
                        } else if b.len() == 2 {
                            children.push((r, self.build_depth2_strategy(b[0], b)));
                        } else {
                            let g2 = heavy_guesses.iter().find(|&&(fr, _)| fr == r).unwrap().1;
                            children.push((r, self.build_depth2_strategy(g2, b)));
                        }
                    }
                    let strat = StrategyNode { guess: g, children };
                    if let Some((ck, ptc)) = canon_entry {
                        self.store_upper_solvable(ck, depth, &strat, &ptc);
                    }
                    return Some(strat);
                }
            }
            if !truncated && !abort.load(Ordering::Relaxed) {
                if let Some((ck, _)) = canon_entry {
                    self.store_upper_impossible(ck, 3);
                }
            }
            return None;
        }

        let mut next_hist_g = hist_guesses.to_vec();
        next_hist_g.push(0);

        for &(_, _, _, _, g) in &scored {
            if self.check_deadline(deadline, abort) {
                return None;
            }
            let buckets = self.game.partition_buckets(g, cands);
            // Fail-first branch ordering: largest capacity-weighted load w = c^2 / ub first
            let mut order: Vec<(u64, usize, usize)> = (0..m)
                .filter(|&r| !buckets[r].is_empty())
                .map(|r| {
                    let sz = buckets[r].len() as u64;
                    let ub = (child_ubs[r] as u64).max(1);
                    let w = (sz * sz * 1024) / ub;
                    (w, buckets[r].len(), r)
                })
                .collect();
            order.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));

            *next_hist_g.last_mut().unwrap() = g;
            let child_stab = stab.refine(self.game, g);
            let mut children = Vec::with_capacity(order.len());
            let mut all_ok = true;
            for (_, sz_r, r) in order {
                *next_hist_fb.last_mut().unwrap() = r;
                if sz_r == 1 {
                    children.push((r, StrategyNode::leaf(buckets[r][0])));
                    continue;
                }
                match self.solve_upper_node(
                    &buckets[r],
                    &next_hist_g,
                    &next_hist_fb,
                    &child_stab,
                    depth - 1,
                    abort,
                    deadline,
                ) {
                    Some(ch) => children.push((r, ch)),
                    None => {
                        all_ok = false;
                        break;
                    }
                }
            }
            if all_ok {
                children.sort_by_key(|(fb, _)| *fb);
                let strat = StrategyNode { guess: g, children };
                if let Some((ck, ptc)) = canon_entry {
                    self.store_upper_solvable(ck, depth, &strat, &ptc);
                }
                return Some(strat);
            }
        }

        if !truncated && self.is_exact_below(depth) && !abort.load(Ordering::Relaxed) {
            if let Some((ck, _)) = canon_entry {
                self.store_upper_impossible(ck, depth);
            }
        }
        None
    }

    fn store_upper_solvable(
        &self,
        canon_key: Vec<u32>,
        depth: usize,
        strat: &StrategyNode,
        perm_to_canon: &Perm,
    ) {
        if canon_key.len() > CANON_SIZE_LIMIT {
            return;
        }
        let mut tt = self.upper_tt.write().unwrap();
        if tt.len() >= MAX_TT_ENTRIES && !tt.contains_key(&canon_key) {
            return;
        }
        let is_new = !tt.contains_key(&canon_key);
        let canon_strat = strat.map_perm(self.game, perm_to_canon);
        let entry = tt.entry(canon_key).or_insert(UpperTtEntry {
            max_impossible: 0,
            solvable: None,
        });
        match &entry.solvable {
            Some((d, _)) if *d <= depth => {}
            _ => entry.solvable = Some((depth, canon_strat)),
        }
        if is_new {
            self.stats
                .canonical_states_stored
                .fetch_add(1, Ordering::Relaxed);
        }
    }

    fn store_upper_impossible(&self, canon_key: Vec<u32>, depth: usize) {
        if canon_key.len() > CANON_SIZE_LIMIT {
            return;
        }
        let mut tt = self.upper_tt.write().unwrap();
        if tt.len() >= MAX_TT_ENTRIES && !tt.contains_key(&canon_key) {
            return;
        }
        let is_new = !tt.contains_key(&canon_key);
        let entry = tt.entry(canon_key).or_insert(UpperTtEntry {
            max_impossible: 0,
            solvable: None,
        });
        if depth > entry.max_impossible {
            entry.max_impossible = depth;
        }
        if is_new {
            self.stats
                .canonical_states_stored
                .fetch_add(1, Ordering::Relaxed);
        }
    }

    // =========================================================================
    // LOWER BOUND: Exact Impossibility Proof Search returning a Refutation DAG
    // =========================================================================

    /// Prove `solve(X, depth) == Impossible` (i.e. `AB(p, c) > depth`).
    /// Returns `Some(RefuteNode)` if PROVEN IMPOSSIBLE, or `None` if SOLVABLE in `depth` moves.
    pub fn prove_impossible(&self, depth: usize) -> Option<RefuteNode> {
        let n = self.game.num_codes;
        if depth == 0 {
            return if n >= 1 {
                Some(RefuteNode::BaseZero)
            } else {
                None
            };
        }
        if depth == 1 {
            return if n >= 2 {
                Some(RefuteNode::BaseOne)
            } else {
                None
            };
        }
        // Check root capacity bound immediately
        if n > self.cap.upper_bound(depth, &[]) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return Some(RefuteNode::CapBound);
        }
        if depth == 2 {
            let all_ids: Vec<u32> = (0..n as u32).collect();
            return if self.game.is_2_solvable_by(0, &all_ids) {
                None
            } else {
                Some(RefuteNode::BaseTwo)
            };
        }

        // By root symmetry (Stab([]) = S_c x S_p), canonical first guess is g_0 = 0.
        // We only need ONE non-terminal feedback r_1 such that C(0, r_1) is (depth-1)-impossible.
        self.stats.add_sym(n, 1);
        let all_ids: Vec<u32> = (0..n as u32).collect();
        let buckets = self.game.partition_buckets(0, &all_ids);
        let m = self.game.num_nonterm_fb;

        // Order candidate adversary replies r_1 by tightness |C(0, r_1)| / ub_{depth-1}(r_1) descending
        let mut r1_order: Vec<(f64, usize, usize)> = (0..m)
            .filter(|&r| !buckets[r].is_empty())
            .map(|r| {
                let ub = self.cap.upper_bound(depth - 1, &[r]).max(1);
                (buckets[r].len() as f64 / ub as f64, buckets[r].len(), r)
            })
            .collect();
        r1_order.sort_by(|a, b| {
            b.0.partial_cmp(&a.0)
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| b.1.cmp(&a.1))
        });

        for &(_, sz, r1) in &r1_order {
            if self.cfg.verbose {
                eprintln!(
                    "[lower depth={}] trying adversary r1={} (|S1|={}, ub={})",
                    depth,
                    self.game.feedbacks[r1],
                    sz,
                    self.cap.upper_bound(depth - 1, &[r1])
                );
            }
            let cands1 = &buckets[r1];
            // Check immediate CapBound on S_1
            if cands1.len() > self.cap.upper_bound(depth - 1, &[r1]) {
                self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
                return Some(RefuteNode::Branch {
                    depth,
                    entries: vec![(0, r1, Arc::new(RefuteNode::CapBound))],
                });
            }

            // Parallelize across all second-guess orbit reps under Stab([0])!
            let hist_g = vec![0u32];
            let hist_fb = vec![r1];
            if let Some(child_refute) =
                self.refute_parallel_branch(cands1, &hist_g, &hist_fb, depth - 1)
            {
                return Some(RefuteNode::Branch {
                    depth,
                    entries: vec![(0, r1, Arc::new(child_refute))],
                });
            }
        }
        None
    }

    /// Refute `(cands, hist_guesses, hist_fbs, depth)` parallelizing across the orbit reps of
    /// legal guesses at this node.
    fn refute_parallel_branch(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        depth: usize,
    ) -> Option<RefuteNode> {
        // Handle base/capacity/leaf depths directly
        if let Some(leaf) = self.try_refute_leaf(cands, hist_guesses, hist_fbs, depth, None) {
            return leaf;
        }

        let stab = Stabilizer::from_history(self.game, hist_guesses);
        let reps = stab.orbit_reps(self.game);
        self.stats.add_sym(self.game.num_codes, reps.len());

        let m = self.game.num_nonterm_fb;
        let term = self.game.terminal_fb_idx;
        let mut child_ubs = vec![0u32; self.game.feedbacks.len()];
        for r in 0..m {
            child_ubs[r] = self.cap.bucket_upper_bound(depth - 1, hist_fbs, r) as u32;
        }

        // Phase 1: ultra-fast capacity-bound screening of all orbit reps
        let mut entries: Vec<Option<(u32, usize, Arc<RefuteNode>)>> = vec![None; reps.len()];
        let mut pending: Vec<(u32, usize, u32)> = Vec::new(); // (worst_bucket, rep_idx, g)
        let mut counts = vec![0u32; self.game.feedbacks.len()];
        let mut cap_instant = 0usize;

        for (idx, &g) in reps.iter().enumerate() {
            self.game.partition_counts(g, cands, &mut counts);
            let mut instant_fb = None;
            let mut max_nt = 0u32;
            for r in 0..m {
                if counts[r] > child_ubs[r] {
                    instant_fb = Some(r);
                    break;
                }
                if counts[r] > max_nt {
                    max_nt = counts[r];
                }
            }
            if let Some(r) = instant_fb {
                self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                entries[idx] = Some((g, r, Arc::new(RefuteNode::CapBound)));
                cap_instant += 1;
            } else {
                pending.push((max_nt, idx, g));
            }
        }

        if self.cfg.verbose {
            eprintln!(
                "  [depth={}] |S|={}, orbits={}, instant_cap_refuted={}, remaining={}",
                depth,
                cands.len(),
                reps.len(),
                cap_instant,
                pending.len()
            );
        }

        // Order pending guesses: smallest worst-bucket first (hardest to refute / most likely to solve ->
        // catches solvable states fastest, and schedules longest jobs first for parallel load balance!)
        pending.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.2.cmp(&b.2)));

        let abort = AtomicBool::new(false);
        let next_task = AtomicUsize::new(0);
        let done_count = AtomicUsize::new(0);
        let results: Vec<RwLock<Option<(usize, Arc<RefuteNode>)>>> =
            (0..pending.len()).map(|_| RwLock::new(None)).collect();

        let num_threads = self.cfg.num_threads.max(1).min(pending.len().max(1));
        let total_pending = pending.len();

        thread::scope(|s| {
            for _ in 0..num_threads {
                let pending_ref = &pending;
                let results_ref = &results;
                let abort_ref = &abort;
                let next_ref = &next_task;
                let done_ref = &done_count;
                let term_idx = term;
                s.spawn(move || loop {
                    if abort_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    let tid = next_ref.fetch_add(1, Ordering::Relaxed);
                    if tid >= total_pending {
                        break;
                    }
                    let (worst_sz, _rep_idx, g) = pending_ref[tid];
                    match self.refute_single_guess(
                        g,
                        cands,
                        hist_guesses,
                        hist_fbs,
                        depth,
                        abort_ref,
                    ) {
                        Some((r, node)) => {
                            *results_ref[tid].write().unwrap() = Some((r, node));
                            let d = done_ref.fetch_add(1, Ordering::Relaxed) + 1;
                            if self.cfg.verbose {
                                eprintln!(
                                    "    [{}/{}] refuted g={} (worst={}) via r={}",
                                    d,
                                    total_pending,
                                    self.game.format_code(g),
                                    worst_sz,
                                    self.game.feedbacks[r]
                                );
                            }
                        }
                        None => {
                            if !abort_ref.load(Ordering::Relaxed) && self.cfg.verbose {
                                eprintln!(
                                    "    [SOLVABLE] g={} (worst={}) survived at depth={}!",
                                    self.game.format_code(g),
                                    worst_sz,
                                    depth
                                );
                            }
                            abort_ref.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                    let _ = term_idx;
                });
            }
        });

        if abort.load(Ordering::Relaxed) {
            return None;
        }

        for (tid, &(_, rep_idx, g)) in pending.iter().enumerate() {
            let (r, node) = results[tid].write().unwrap().take()?;
            entries[rep_idx] = Some((g, r, node));
        }

        let final_entries: Vec<(u32, usize, Arc<RefuteNode>)> =
            entries.into_iter().map(|e| e.unwrap()).collect();

        Some(RefuteNode::Branch {
            depth,
            entries: final_entries,
        })
    }

    /// Check if `depth` can be handled directly as a base/capacity/leaf node.
    /// Returns `Some(Some(node))` if refuted, `Some(None)` if proven solvable, or `None` to branch.
    fn try_refute_leaf(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        depth: usize,
        abort: Option<&AtomicBool>,
    ) -> Option<Option<RefuteNode>> {
        let n = cands.len();
        if n == 0 {
            return Some(None);
        }
        if depth == 0 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return Some(Some(RefuteNode::BaseZero));
        }
        if depth == 1 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return Some(if n >= 2 {
                Some(RefuteNode::BaseOne)
            } else {
                None
            });
        }
        if n > self.cap.info_bound.get(depth).copied().unwrap_or(usize::MAX) {
            self.stats.pruned_info_bound.fetch_add(1, Ordering::Relaxed);
            return Some(Some(RefuteNode::CapBound));
        }
        if n > self.cap.upper_bound(depth, hist_fbs) {
            self.stats.pruned_cap_bound.fetch_add(1, Ordering::Relaxed);
            return Some(Some(RefuteNode::CapBound));
        }
        if n <= 2 {
            self.stats.pruned_cand_count.fetch_add(1, Ordering::Relaxed);
            return Some(None);
        }
        if depth == 2 {
            return Some(
                if self.find_2_solving_guess(cands, hist_guesses, hist_fbs).is_some() {
                    None
                } else {
                    Some(RefuteNode::BaseTwo)
                },
            );
        }
        if depth == 3 && self.cfg.refute_leaf_depth >= 3 {
            return Some(
                if self
                    .find_3_solving_guess(cands, hist_guesses, hist_fbs, abort)
                    .is_some()
                {
                    None
                } else {
                    Some(RefuteNode::BaseThree)
                },
            );
        }
        None
    }

    /// Find ONE non-terminal reply `r` for guess `g` such that `cands ∩ C(g, r)` is `(depth-1)`-impossible.
    fn refute_single_guess(
        &self,
        g: u32,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        depth: usize,
        abort: &AtomicBool,
    ) -> Option<(usize, Arc<RefuteNode>)> {
        let m = self.game.num_nonterm_fb;
        let buckets = self.game.partition_buckets(g, cands);

        // Order adversary replies r by largest ratio |B_r| / ub_{depth-1}(r) first
        let mut order: Vec<(f64, usize, usize)> = (0..m)
            .filter(|&r| !buckets[r].is_empty())
            .map(|r| {
                let ub = self.cap.bucket_upper_bound(depth - 1, hist_fbs, r).max(1);
                (buckets[r].len() as f64 / ub as f64, buckets[r].len(), r)
            })
            .collect();
        order.sort_by(|a, b| {
            b.0.partial_cmp(&a.0)
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| b.1.cmp(&a.1))
        });

        let mut next_g = hist_guesses.to_vec();
        next_g.push(g);
        let mut next_fb = hist_fbs.to_vec();
        next_fb.push(0);

        for &(_, _, r) in &order {
            if abort.load(Ordering::Relaxed) {
                return None;
            }
            *next_fb.last_mut().unwrap() = r;
            if let Some(node) = self.refute_node(&buckets[r], &next_g, &next_fb, depth - 1, abort)
            {
                return Some((r, node));
            }
        }
        None
    }

    /// Recursive exact refutation of `(cands, hist_guesses, hist_fbs, depth)`.
    fn refute_node(
        &self,
        cands: &[u32],
        hist_guesses: &[u32],
        hist_fbs: &[usize],
        depth: usize,
        abort: &AtomicBool,
    ) -> Option<Arc<RefuteNode>> {
        if abort.load(Ordering::Relaxed) {
            return None;
        }
        self.stats.states_explored.fetch_add(1, Ordering::Relaxed);

        if let Some(leaf_res) =
            self.try_refute_leaf(cands, hist_guesses, hist_fbs, depth, Some(abort))
        {
            return leaf_res.map(Arc::new);
        }

        // Canonical-state memoization lookup
        let (canon_key, perm_to_canon) = if cands.len() <= CANON_SIZE_LIMIT {
            canonicalize_candidate_set(self.game, cands)
        } else {
            (cands.to_vec(), Perm::identity(self.game.p, self.game.c))
        };

        {
            let tt = self.lower_tt.read().unwrap();
            if let Some(entry) = tt.get(&canon_key) {
                if entry.min_solvable <= depth {
                    self.stats.memo_hits.fetch_add(1, Ordering::Relaxed);
                    return None;
                }
                if let Some((d_imp, ref target_node, ref target_perm)) = entry.impossible {
                    if d_imp >= depth {
                        self.stats.memo_hits.fetch_add(1, Ordering::Relaxed);
                        let tau = target_perm.inverse().compose(&perm_to_canon);
                        return Some(Arc::new(RefuteNode::Transport {
                            depth,
                            tau,
                            target: Arc::clone(target_node),
                        }));
                    }
                }
            }
        }
        self.stats.memo_misses.fetch_add(1, Ordering::Relaxed);

        // Must refute EVERY orbit representative g under Stab(H)
        let stab = Stabilizer::from_history(self.game, hist_guesses);
        let reps = stab.orbit_reps(self.game);
        self.stats.add_sym(self.game.num_codes, reps.len());

        let m = self.game.num_nonterm_fb;
        let mut child_ubs = vec![0u32; self.game.feedbacks.len()];
        for r in 0..m {
            child_ubs[r] = self.cap.bucket_upper_bound(depth - 1, hist_fbs, r) as u32;
        }

        let mut entries: Vec<Option<(u32, usize, Arc<RefuteNode>)>> = vec![None; reps.len()];
        let mut pending: Vec<(u32, usize, u32)> = Vec::new();
        let mut counts = vec![0u32; self.game.feedbacks.len()];

        for (idx, &g) in reps.iter().enumerate() {
            if abort.load(Ordering::Relaxed) {
                return None;
            }
            self.game.partition_counts(g, cands, &mut counts);
            let mut instant_fb = None;
            let mut max_nt = 0u32;
            for r in 0..m {
                if counts[r] > child_ubs[r] {
                    instant_fb = Some(r);
                    break;
                }
                if counts[r] > max_nt {
                    max_nt = counts[r];
                }
            }
            if let Some(r) = instant_fb {
                self.stats.pruned_bucket_cap.fetch_add(1, Ordering::Relaxed);
                entries[idx] = Some((g, r, Arc::new(RefuteNode::CapBound)));
            } else {
                pending.push((max_nt, idx, g));
            }
        }

        // Try smallest worst-bucket guesses first (aborts fastest if state is actually solvable!)
        pending.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.2.cmp(&b.2)));

        for &(_, rep_idx, g) in &pending {
            if abort.load(Ordering::Relaxed) {
                return None;
            }
            match self.refute_single_guess(g, cands, hist_guesses, hist_fbs, depth, abort) {
                Some((r, node)) => {
                    entries[rep_idx] = Some((g, r, node));
                }
                None => {
                    if !abort.load(Ordering::Relaxed) {
                        self.store_lower_solvable(canon_key, depth);
                    }
                    return None;
                }
            }
        }

        if abort.load(Ordering::Relaxed) {
            return None;
        }
        let final_entries: Vec<(u32, usize, Arc<RefuteNode>)> =
            entries.into_iter().map(|e| e.unwrap()).collect();
        let node = Arc::new(RefuteNode::Branch {
            depth,
            entries: final_entries,
        });
        self.store_lower_impossible(canon_key, depth, Arc::clone(&node), perm_to_canon);
        Some(node)
    }

    fn store_lower_solvable(&self, canon_key: Vec<u32>, depth: usize) {
        if canon_key.len() > CANON_SIZE_LIMIT {
            return;
        }
        let mut tt = self.lower_tt.write().unwrap();
        if tt.len() >= MAX_TT_ENTRIES && !tt.contains_key(&canon_key) {
            return;
        }
        let is_new = !tt.contains_key(&canon_key);
        let entry = tt.entry(canon_key).or_insert(LowerTtEntry {
            min_solvable: usize::MAX,
            impossible: None,
        });
        if depth < entry.min_solvable {
            entry.min_solvable = depth;
        }
        if is_new {
            self.stats
                .canonical_states_stored
                .fetch_add(1, Ordering::Relaxed);
        }
    }

    fn store_lower_impossible(
        &self,
        canon_key: Vec<u32>,
        depth: usize,
        node: Arc<RefuteNode>,
        perm_to_canon: Perm,
    ) {
        if canon_key.len() > CANON_SIZE_LIMIT {
            return;
        }
        let mut tt = self.lower_tt.write().unwrap();
        if tt.len() >= MAX_TT_ENTRIES && !tt.contains_key(&canon_key) {
            return;
        }
        let is_new = !tt.contains_key(&canon_key);
        let entry = tt.entry(canon_key).or_insert(LowerTtEntry {
            min_solvable: usize::MAX,
            impossible: None,
        });
        match &entry.impossible {
            Some((d, _, _)) if *d >= depth => {}
            _ => entry.impossible = Some((depth, node, perm_to_canon)),
        }
        if is_new {
            self.stats
                .canonical_states_stored
                .fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// Compute sound bucket-level 5-move capacity upper bound `cap_5(C(g0, r))` for each non-terminal `r`.
fn compute_cap5_bucket_ub(game: &Game, cap: &CapacityTable) -> Vec<usize> {
    let m = game.num_nonterm_fb;
    let n = game.num_codes;
    let all_ids: Vec<u32> = (0..n as u32).collect();
    let g0_buckets = game.partition_buckets(0, &all_ids);
    let stab0 = Stabilizer::from_history(game, &[0]);
    let g2_reps = stab0.orbit_reps(game);

    let mut cap5_bucket_ub = vec![0usize; m];
    let mut counts = vec![0u32; game.feedbacks.len()];
    for r in 0..m {
        let b_r = &g0_buckets[r];
        let mut best = 0usize;
        for &g2 in &g2_reps {
            game.partition_counts(g2, b_r, &mut counts);
            let mut total = if game.feedback_idx(0, g2) == r { 1 } else { 0 };
            for r2 in 0..m {
                let sz = counts[r2] as usize;
                if sz > 0 {
                    total += sz.min(cap.cap4_bucket_ub[r]).min(cap.cap4_bucket_ub[r2]);
                }
            }
            if total > best {
                best = total;
            }
        }
        cap5_bucket_ub[r] = best.min(b_r.len()).min(cap.cap5_global_ub);
    }
    cap5_bucket_ub
}
