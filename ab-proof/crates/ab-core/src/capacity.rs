use crate::game::Game;
use crate::symmetry::Stabilizer;
use std::thread;

/// Sound capacity upper bounds (and exact capacities up to depth 4 where tractable)
/// computed directly from the AB(p, c) game rules.
///
/// Definition:
///   `cap_k(T)` = maximum number of secrets in `T` that any adaptive `k`-guess
///   strategy (allowed all legal guesses `G`) can solve within `k` guesses.
///
/// Exact identities used:
///   - `cap_0(T) = 0`
///   - `cap_1(T) = min(1, |T|)`
///   - `cap_2(T) = max_{g in G} (# distinct feedbacks of g on T)`
///   - `cap_k(T) = max_{g in G} ( [g in T] + sum_{r != term} cap_{k-1}(T ∩ C(g, r)) )`
///   - Monotonicity: `T ⊆ U => cap_k(T) <= cap_k(U)`.
///   - Symmetry: `cap_k(C(g, r)) = cap_k(C(g_0, r))` for every legal `g`.
#[derive(Clone, Debug)]
pub struct CapacityTable {
    pub num_nonterm_fb: usize,
    /// Naive information-theoretic branching bound `I_k` (`I_1=1, I_k = 1 + M * I_{k-1}`).
    pub info_bound: Vec<usize>,
    /// Exact `cap_2(X)`.
    pub cap2_global: usize,
    /// Exact `cap_2(C(g_0, r))` for each non-terminal feedback `r`.
    pub cap2_bucket: Vec<usize>,
    /// Exact `cap_3(X) = 1 + sum_{r != term} cap_2(C(g_0, r))`.
    pub cap3_global: usize,
    /// Exact `cap_3(C(g_0, r))` for each non-terminal feedback `r`.
    pub cap3_bucket: Vec<usize>,
    /// Exact `cap_4(X) = 1 + sum_{r != term} cap_3(C(g_0, r))`.
    pub cap4_global: usize,
    /// Sound upper bound on `cap_4(C(g_0, r))` for each non-terminal feedback `r`.
    pub cap4_bucket_ub: Vec<usize>,
    /// Sound upper bound on `cap_5(X) = 1 + sum_{r != term} cap4_bucket_ub[r]`.
    pub cap5_global_ub: usize,
    /// Bucket sizes `|C(g_0, r)|` for each feedback `r` (including terminal).
    pub first_bucket_sizes: Vec<usize>,
}

impl CapacityTable {
    pub fn compute(game: &Game, num_threads: usize) -> Self {
        let m = game.num_nonterm_fb;
        let n = game.num_codes;

        // 1. Naive information-theoretic bounds
        let mut info_bound = vec![0usize; 12];
        info_bound[1] = 1;
        for d in 2..info_bound.len() {
            info_bound[d] = 1usize
                .saturating_add(m.saturating_mul(info_bound[d - 1]))
                .min(n);
        }

        // 2. Partition all secrets by canonical first guess g_0 = 0
        let all_ids: Vec<u32> = (0..n as u32).collect();
        let g0_buckets = game.partition_buckets(0, &all_ids);
        let first_bucket_sizes: Vec<usize> = g0_buckets.iter().map(|b| b.len()).collect();

        // Orbit reps of second guesses under Stab([0])
        let stab0 = Stabilizer::from_history(game, &[0]);
        let g2_reps = stab0.orbit_reps(game);

        // 3. Exact cap_2(X) and exact cap_2(C(g_0, r))
        let cap2_global = (m + 1).min(n);
        let mut cap2_bucket = vec![0usize; m];
        for r in 0..m {
            let b = &g0_buckets[r];
            let max_possible = b.len().min(cap2_global);
            let mut best = 0usize;
            for &g2 in &g2_reps {
                let df = game.distinct_feedbacks_count(g2, b);
                if df > best {
                    best = df;
                    if best == max_possible {
                        break;
                    }
                }
            }
            cap2_bucket[r] = best;
        }

        // 4. Exact cap_3(X)
        let cap3_global = (1 + cap2_bucket.iter().sum::<usize>()).min(n);

        // 5. Exact cap_3(C(g_0, r)) for all r in 0..m (parallelized across g2_reps)
        // For each g2 in g2_reps, compute Stab([0, g2]) orbit reps once, then evaluate
        // every non-terminal r in 0..m!
        let threads = num_threads.max(1).min(g2_reps.len().max(1));
        let chunk_size = (g2_reps.len() + threads - 1) / threads;

        let partials: Vec<Vec<usize>> = thread::scope(|s| {
            let mut handles = Vec::new();
            for chunk in g2_reps.chunks(chunk_size) {
                let g0_buckets_ref = &g0_buckets;
                let cap2_bucket_ref = &cap2_bucket;
                handles.push(s.spawn(move || {
                    let mut local_best = vec![0usize; m];
                    for &g2 in chunk {
                        let stab02 = Stabilizer::from_history(game, &[0, g2]);
                        let g3_reps = stab02.orbit_reps(game);
                        let g2_fb_from_g0 = game.feedback_idx(0, g2);

                        for r in 0..m {
                            let b_r = &g0_buckets_ref[r];
                            let sub_buckets = game.partition_buckets(g2, b_r);
                            let mut total = if g2_fb_from_g0 == r { 1usize } else { 0usize };
                            // Quick upper bound check to avoid work if this g2 cannot beat local_best[r]
                            let mut optimistic = total;
                            for r2 in 0..m {
                                let sz = sub_buckets[r2].len();
                                if sz > 0 {
                                    optimistic += sz.min(cap2_bucket_ref[r]).min(cap2_bucket_ref[r2]);
                                }
                            }
                            if optimistic <= local_best[r] {
                                continue;
                            }

                            for r2 in 0..m {
                                let sub = &sub_buckets[r2];
                                let sz = sub.len();
                                if sz == 0 {
                                    continue;
                                }
                                let ub = sz.min(cap2_bucket_ref[r]).min(cap2_bucket_ref[r2]);
                                let c2 = if sz <= 1 {
                                    sz
                                } else {
                                    let mut best_c2 = 0usize;
                                    for &g3 in &g3_reps {
                                        let df = game.distinct_feedbacks_count(g3, sub);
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
                                // Incremental optimistic pruning
                                optimistic -= ub - c2;
                                if optimistic <= local_best[r] {
                                    break;
                                }
                            }
                            if total > local_best[r] {
                                local_best[r] = total;
                            }
                        }
                    }
                    local_best
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });

        let mut cap3_bucket = vec![0usize; m];
        for part in partials {
            for r in 0..m {
                if part[r] > cap3_bucket[r] {
                    cap3_bucket[r] = part[r];
                }
            }
        }
        for r in 0..m {
            cap3_bucket[r] = cap3_bucket[r].min(g0_buckets[r].len());
        }

        // 6. Exact cap_4(X)
        let cap4_global = (1 + cap3_bucket.iter().sum::<usize>()).min(n);

        // 7. Sound upper bound cap_4_bucket_ub[r] on cap_4(C(g_0, r))
        // For each g2 in g2_reps:
        //   cap_4(C(g_0, r)) <= max_{g2} ( [g2 in C(g_0, r)] + sum_{r2 != term} min(|sub|, cap3_bucket[r], cap3_bucket[r2]) )
        let mut cap4_bucket_ub = vec![0usize; m];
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
                        total += sz.min(cap3_bucket[r]).min(cap3_bucket[r2]);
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
            num_nonterm_fb: m,
            info_bound,
            cap2_global,
            cap2_bucket,
            cap3_global,
            cap3_bucket,
            cap4_global,
            cap4_bucket_ub,
            cap5_global_ub,
            first_bucket_sizes,
        }
    }

    /// Sound upper bound on `cap_d(S)` where `S ⊆ ⋂_{r in hist_fbs} C(g_i, r)`.
    #[inline]
    pub fn upper_bound(&self, depth: usize, hist_fbs: &[usize]) -> usize {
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
            d => {
                if d < self.info_bound.len() {
                    self.info_bound[d]
                } else {
                    usize::MAX
                }
            }
        }
    }

    /// Sound upper bound on a single child bucket `S ∩ C(g, fb_idx)` at remaining depth `child_depth`,
    /// given existing history bound `parent_hist_ub` (Wait: pass `hist_fbs` + `fb_idx`).
    #[inline]
    pub fn bucket_upper_bound(&self, child_depth: usize, hist_fbs: &[usize], new_fb: usize) -> usize {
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
