mod cert;
mod solver;
mod stats;

use ab_core::{CapacityTable, Game, Stabilizer};
use cert::{write_refute_cert, write_strategy_cert};
use solver::{ExactSolver, SolverConfig};
use stats::peak_memory_bytes;
use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::path::PathBuf;
use std::time::Instant;

fn usage() {
    eprintln!("Usage:");
    eprintln!("  ab-solver inspect --p <P> --c <C> [--threads <T>]");
    eprintln!("  ab-solver solve --p <P> --c <C> [--threads <T>] [--out-dir <DIR>] [--depth <D>] [--mode exact|upper|lower] [--leaf-depth 2|3]");
    eprintln!("                  [--upper-beam <K>] [--beam-d5 <K5>] [--beam-d4 <K4>] [--beam-d3 <K3>]");
    eprintln!("                  [--score minimax|ratio|entropy|hybrid|worst-w|mix|cubic]");
    eprintln!("                  [--only-r1 <FB>] [--only-g2 <code_csv>] [--par-mode g2|r2|d5] [--max-g2 <K>] [--timeout-secs <S>] [--quiet]");
}

fn parse_code_csv(game: &Game, s: &str) -> Result<u32, String> {
    let parts: Vec<&str> = s.trim().split(',').collect();
    if parts.len() != game.p {
        return Err(format!("code '{}' does not have length {}", s, game.p));
    }
    let mut syms = Vec::with_capacity(game.p);
    let mut used = vec![false; game.c];
    for part in parts {
        let v: usize = part
            .trim()
            .parse()
            .map_err(|_| format!("invalid symbol '{}' in code '{}'", part, s))?;
        if v >= game.c || used[v] {
            return Err(format!("invalid or duplicate symbol {} in code '{}'", v, s));
        }
        used[v] = true;
        syms.push(v as u8);
    }
    Ok(game.code_to_id(&syms))
}

fn parse_arg(args: &[String], flag: &str) -> Option<String> {
    for i in 0..args.len() {
        if args[i] == flag && i + 1 < args.len() {
            return Some(args[i + 1].clone());
        }
    }
    None
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn cmd_inspect(p: usize, c: usize, threads: usize) {
    let t0 = Instant::now();
    let game = Game::new(p, c);
    let cap = CapacityTable::compute(&game, threads);
    let dt = t0.elapsed().as_secs_f64();

    println!("=== AB({}, {}) Structural & Capacity Analysis ===", p, c);
    println!("Secret count P(c,p)     : {}", game.num_codes);
    println!("Non-terminal feedbacks  : {}", game.num_nonterm_fb);
    println!("Packed SWAR enabled     : {}", game.use_packed);
    println!("Capacity compute time   : {:.3} s", dt);
    println!("Info bounds I_1..I_7    : {:?}", &cap.info_bound[1..8]);
    println!("Exact cap_2(X)          : {}", cap.cap2_global);
    println!("Exact cap_3(X)          : {}", cap.cap3_global);
    println!("Exact cap_4(X)          : {}", cap.cap4_global);
    println!("Sound cap_5_ub(X)       : {}", cap.cap5_global_ub);

    let stab0 = Stabilizer::from_history(&game, &[0]);
    let g2_reps = stab0.orbit_reps_with_sizes(&game);
    println!(
        "Stab([g0]) order        : {} (|H_pos|={}, |Unused|={})",
        stab0.order(),
        stab0.pos_elems.len(),
        stab0.unused_syms.len()
    );
    println!("Second-guess orbits     : {}", g2_reps.len());

    let all_ids: Vec<u32> = (0..game.num_codes as u32).collect();
    let buckets = game.partition_buckets(0, &all_ids);
    println!("\nFirst-guess g0={} partition & capacities:", game.format_code(0));
    println!(
        "{:<8} {:>8} {:>8} {:>8} {:>10} {:>10}",
        "Reply", "|C(g0,r)|", "cap2", "cap3", "cap4_ub", "best_g2_w"
    );
    let mut counts = vec![0u32; game.feedbacks.len()];
    let term = game.terminal_fb_idx;
    for r in 0..game.num_nonterm_fb {
        let b = &buckets[r];
        let mut best_w = usize::MAX;
        for rep in &g2_reps {
            game.partition_counts(rep.rep, b, &mut counts);
            let w = (0..game.num_nonterm_fb)
                .map(|k| counts[k] as usize)
                .max()
                .unwrap_or(0);
            if w < best_w {
                best_w = w;
            }
        }
        println!(
            "{:<8} {:>8} {:>8} {:>8} {:>10} {:>10}",
            game.feedbacks[r].to_string(),
            b.len(),
            cap.cap2_bucket[r],
            cap.cap3_bucket[r],
            cap.cap4_bucket_ub[r],
            best_w
        );
    }
    println!(
        "{:<8} {:>8}",
        game.feedbacks[term].to_string(),
        buckets[term].len()
    );
}

struct SolveCliOpts {
    p: usize,
    c: usize,
    threads: usize,
    out_dir: PathBuf,
    target_depth: Option<usize>,
    mode: String,
    leaf_depth: usize,
    upper_beam: usize,
    beam_d5: Option<usize>,
    beam_d4: Option<usize>,
    beam_d3: Option<usize>,
    upper_score_mode: u8,
    only_r1: Option<String>,
    only_g2: Option<String>,
    par_mode: u8,
    max_g2: usize,
    timeout_secs: Option<f64>,
    verbose: bool,
    raw_cmd: String,
}

fn cmd_solve(opts: SolveCliOpts) {
    let p = opts.p;
    let c = opts.c;
    let threads = opts.threads;
    let out_dir = opts.out_dir;
    let target_depth = opts.target_depth;
    let mode = opts.mode.as_str();
    let leaf_depth = opts.leaf_depth;
    let verbose = opts.verbose;
    let raw_cmd = opts.raw_cmd.as_str();

    fs::create_dir_all(&out_dir).expect("failed to create out_dir");

    let t_total = Instant::now();
    let game = Game::new(p, c);
    let t_cap = Instant::now();
    let cap = CapacityTable::compute(&game, threads);
    let cap_secs = t_cap.elapsed().as_secs_f64();

    if verbose {
        eprintln!(
            "AB({},{}): N={}, M={}, cap2={}, cap3={}, cap4={}, cap5_ub={} (cap {:.3}s)",
            p,
            c,
            game.num_codes,
            game.num_nonterm_fb,
            cap.cap2_global,
            cap.cap3_global,
            cap.cap4_global,
            cap.cap5_global_ub,
            cap_secs
        );
    }

    let only_r1_idx: Option<(String, usize)> = opts.only_r1.as_ref().map(|s| {
        let idx = game
            .parse_feedback(s)
            .unwrap_or_else(|| panic!("invalid --only-r1 feedback '{}' for AB({},{})", s, p, c));
        if idx == game.terminal_fb_idx {
            panic!("--only-r1 must be a non-terminal feedback, got '{}'", s);
        }
        (game.feedbacks[idx].to_string(), idx)
    });

    let only_g2_id: Option<u32> = opts.only_g2.as_ref().map(|s| {
        parse_code_csv(&game, s)
            .unwrap_or_else(|e| panic!("invalid --only-g2 '{}': {}", s, e))
    });

    // Determine initial sound capacity lower bound: smallest d where N <= cap.upper_bound(d, &[])
    let mut initial_lb = 1usize;
    while game.num_codes > cap.upper_bound(initial_lb, &[]) {
        initial_lb += 1;
    }

    let mut proven_lb: usize = initial_lb;
    let mut proven_ub: Option<usize> = None;
    let mut branch_ub: Option<usize> = None;
    let mut strat_cert_path: Option<String> = None;
    let mut strat_cert_sha: Option<String> = None;
    let mut strat_nodes: usize = 0;
    let mut refute_cert_path: Option<String> = None;
    let mut refute_cert_sha: Option<String> = None;
    let mut refute_nodes: usize = 0;

    let is_heuristic = opts.upper_beam > 0
        || opts.beam_d5.unwrap_or(0) > 0
        || opts.beam_d4.unwrap_or(0) > 0
        || opts.beam_d3.unwrap_or(0) > 0
        || opts.max_g2 > 0
        || opts.only_g2.is_some()
        || opts.timeout_secs.is_some();

    if mode != "upper" && (is_heuristic || only_r1_idx.is_some()) {
        eprintln!(
            "Error: upper-only/heuristic flags (--upper-beam, --beam-d*, --only-r1, --only-g2, --max-g2, --timeout-secs) are only allowed with --mode upper"
        );
        std::process::exit(1);
    }

    let solver = ExactSolver::new(
        &game,
        &cap,
        SolverConfig {
            num_threads: threads,
            refute_leaf_depth: leaf_depth,
            upper_beam: opts.upper_beam,
            beam_d5: opts.beam_d5,
            beam_d4: opts.beam_d4,
            beam_d3: opts.beam_d3,
            upper_score_mode: opts.upper_score_mode,
            par_mode: opts.par_mode,
            max_g2: opts.max_g2,
            only_g2: only_g2_id,
            timeout_secs: opts.timeout_secs,
            verbose,
        },
    );

    let mut upper_secs = 0.0f64;
    let mut lower_secs = 0.0f64;

    match mode {
        "upper" => {
            let d = target_depth.unwrap_or(initial_lb);
            let t0 = Instant::now();
            if let Some((ref fb_str, r1_idx)) = only_r1_idx {
                if let Some(branch_root) = solver.solve_upper_r1(d, r1_idx) {
                    upper_secs = t0.elapsed().as_secs_f64();
                    let path = out_dir.join(format!("branch_r1_{}_d{}.strategy.cert", fb_str, d));
                    let (nodes, sha) = write_strategy_cert(&game, d - 1, &branch_root, &path)
                        .expect("write branch strategy cert");
                    branch_ub = Some(d);
                    strat_nodes = nodes;
                    strat_cert_path = Some(path.display().to_string());
                    strat_cert_sha = Some(sha);
                    println!(
                        "BRANCH PROVEN: AB({},{}) r1={} <= {} (subtree depth={}, {} nodes, g2={}, {:.3}s)",
                        p,
                        c,
                        fb_str,
                        d,
                        d - 1,
                        nodes,
                        game.format_code(branch_root.guess),
                        upper_secs
                    );
                } else {
                    upper_secs = t0.elapsed().as_secs_f64();
                    if is_heuristic {
                        println!(
                            "BRANCH NOT FOUND (heuristic/budgeted): AB({},{}) r1={} d={} ({:.3}s)",
                            p, c, fb_str, d, upper_secs
                        );
                    } else {
                        println!(
                            "BRANCH IMPOSSIBLE (exact): AB({},{}) r1={} d={} ({:.3}s)",
                            p, c, fb_str, d, upper_secs
                        );
                    }
                }
            } else if let Some(root) = solver.solve_upper(d) {
                upper_secs = t0.elapsed().as_secs_f64();
                let path = out_dir.join(format!("ab_{}_{}_upper_d{}.strategy.cert", p, c, d));
                let (nodes, sha) =
                    write_strategy_cert(&game, d, &root, &path).expect("write strategy cert");
                proven_ub = Some(d);
                strat_nodes = nodes;
                strat_cert_path = Some(path.display().to_string());
                strat_cert_sha = Some(sha);
                println!("UPPER BOUND PROVEN: AB({},{}) <= {} ({} nodes, {:.3}s)", p, c, d, nodes, upper_secs);
            } else {
                upper_secs = t0.elapsed().as_secs_f64();
                if is_heuristic {
                    println!(
                        "UPPER BOUND NOT FOUND (heuristic/budgeted): AB({},{}) d={} ({:.3}s)",
                        p, c, d, upper_secs
                    );
                } else {
                    println!("UPPER BOUND FAILED: AB({},{}) > {} ({:.3}s)", p, c, d, upper_secs);
                }
            }
        }
        "lower" => {
            let d = target_depth.unwrap_or(initial_lb.saturating_sub(1));
            let t0 = Instant::now();
            if let Some(refute_root) = solver.prove_impossible(d) {
                lower_secs = t0.elapsed().as_secs_f64();
                let path = out_dir.join(format!("ab_{}_{}_lower_d{}.refute.cert", p, c, d));
                let (nodes, sha) =
                    write_refute_cert(&game, d, &refute_root, &path).expect("write refute cert");
                proven_lb = d + 1;
                refute_nodes = nodes;
                refute_cert_path = Some(path.display().to_string());
                refute_cert_sha = Some(sha);
                println!("LOWER BOUND PROVEN: AB({},{}) >= {} (refuted d={}, {} nodes, {:.3}s)", p, c, d + 1, d, nodes, lower_secs);
            } else {
                lower_secs = t0.elapsed().as_secs_f64();
                println!("LOWER BOUND FAILED: AB({},{}) <= {} ({:.3}s)", p, c, d, lower_secs);
            }
        }
        "exact" => {
            // Strategy:
            // 1. Find smallest k >= initial_lb for which a depth-k strategy exists?
            //    Wait: checking solve_upper at a slightly generous k is super fast, whereas
            //    proving impossible at k-1 is best done with prove_impossible(k-1)!
            //    So we start from `d = target_depth.unwrap_or(initial_lb)`:
            //    First find an upper bound `ub` by trying `solve_upper(d)`?
            //    Wait: if `d = initial_lb` is actually impossible (like d=6 for AB(5,9)),
            //    calling `solve_upper(6)` would explore a full impossible search WITHOUT producing
            //    a refutation certificate, wasting time!
            //    Instead, test `d` upwards for `prove_impossible(d)` OR try `solve_upper(d)` smartly:
            //    Better:
            //    - Try `prove_impossible(d)` starting at `d = initial_lb`? Wait: if `d = initial_lb` IS solvable
            //      (like AB(5,5) at d=5?), `prove_impossible(5)` aborts IMMEDIATELY as soon as a winning guess is found,
            //      OR even cleaner: check if `target_depth` was given, else start by finding a fast upper bound
            //      with `d_try = initial_lb`, wait: how can we avoid wasting time on impossible `solve_upper(d)`?
            //      Look! For `AB(p,c)`, `d = initial_lb` is ALWAYS `<= AB(p,c)`.
            //      If we check `prove_impossible(d)`:
            //        - If `AB(p,c) > d`, `prove_impossible(d)` PROVES it AND outputs the refutation certificate!
            //        - If `AB(p,c) <= d`, `prove_impossible(d)` aborts on the FIRST winning guess `g_2` (fast!),
            //          and THEN `solve_upper(d)` immediately constructs the depth-`d` strategy certificate!
            //      WAIT A SECOND! That NEVER wastes work!
            //      Let's double check when `d = initial_lb`:
            //      Suppose `initial_lb = 5` and true answer is `5`:
            //        - First we need lower bound `4` (`prove_impossible(4)` -> instant `CapBound` since `initial_lb = 5`!)
            //        - Then check `solve_upper(5)` -> SUCCEEDS fast! DONE (`LB=5, UB=5`)!
            //      Suppose `initial_lb = 5` and true answer is `6`:
            //        - `prove_impossible(4)` -> instant `CapBound`.
            //        - `prove_impossible(5)` -> PROVES impossible AND emits refutation cert for d=5!
            //        - `prove_impossible(6)` -> aborts as soon as `r_1` is 5-solvable! Wait: if `solve_upper(6)` is faster than
            //          refuting `r_1`? Let's test `r_1` feasibility via `solve_upper` ONLY when `d >= initial_lb + 1`!
            //      Actually, even cleaner:
            //        Start at `d = initial_lb`.
            //        First check `prove_impossible(d)`:
            //          - If `d` is IMPOSSIBLE: we immediately get the refutation cert for `d`, set `proven_lb = d + 1`, increment `d`, repeat!
            //          - If `d` is NOT IMPOSSIBLE (solvable!): then `AB(p, c) <= d` AND `AB(p, c) >= d` (since `d-1` was already proven impossible)!
            //            So `AB(p, c) == d` EXACTLY!
            //            If `d == initial_lb` and `d > 1`, emit the instant `CapBound` refutation cert for `d - 1`!
            //            Then call `solve_upper(d)` to construct & emit the full depth-`d` strategy cert!
            //      WAIT A SECOND! Check what happens for AB(5,9):
            //        - `initial_lb` = 5 (since `cap_4(X) < 15120`, `cap_5_ub(X) >= 15120`? Let's check!).
            //        - If `initial_lb = 6` (if `cap_5_ub < 15120`) or `5`:
            //          At `d = 5`: `prove_impossible(5)` proves d=5 impossible (instant or fast), sets `proven_lb = 6`.
            //          At `d = 6`: `prove_impossible(6)` proves d=6 impossible AND writes `ab_5_9_lower_d6.refute.cert`! Sets `proven_lb = 7`.
            //          At `d = 7`: Wait — BEFORE calling `prove_impossible(7)` (which would check `0A3B` at depth 6, where it would check `g_2`s until one is 6-solvable!),
            //          Wait: in `prove_impossible(7)`, the VERY FIRST `g_2` tried is the smallest worst-bucket `g_2 = [1,0,5,6,7]` (worst=852),
            //          Wait: in `refute_single_guess` at depth 6, it checks if `r_2` (852) is 5-impossible, which fails as soon as a 5-solving `g_3` is found...
            //          AND calling `solve_upper(7)` directly is ALSO super fast (~1s) because 7 IS solvable!
            //      Even better: if the user passes `--depth D` in `exact` mode, we prove `upper(D)` AND `lower(D-1)` directly!
            //      And if `--depth` is NOT passed:
            //        At each `d` starting from `initial_lb`:
            //        If `d == initial_lb`: emit `prove_impossible(d - 1)` (if `d >= 2`) so we have a lower cert for `d-1`.
            //        Then test `prove_impossible(d)`:
            //        Wait — if `d` IS solvable (say `d = 7` for `AB(5,9)`), `prove_impossible(7)` tries ALL `M = 18` replies `r_1` before returning `None` (which is fine if each aborts fast, OR even faster: run `solve_upper(d)` ONLY when `d` looks solvable? How do we tell if `d` looks solvable? Check the single hardest bucket `r_1` with `solve_upper_node(C(0, r_1), d - 1)`? NO — if `d` is impossible, `solve_upper_node` doesn't produce a refutation cert!).
            //        Wait: in `prove_impossible(d)`, for `r_1` (the single hardest bucket, e.g. `0A3B`), if `0A3B` IS `(d-1)`-solvable, wait: could ANOTHER bucket `r_1'` be `(d-1)`-impossible while `0A3B` is solvable? Almost never, EXCEPT we must be 100% exact!
            //        So in `exact` mode without `--depth`:
            //        1. Loop `d = initial_lb, initial_lb + 1, ...`:
            //           First try `prove_impossible(d)`:
            //             - If `Some(refute)`: `proven_lb = d + 1`, save latest `(d, refute)`. Continue to `d + 1`!
            //             - If `None`: `d` IS SOLVABLE! Break!
            //        2. Now we know `exact = d`!
            //           - If we don't yet have a refutation cert for `d - 1` (i.e. `d == initial_lb` and `d >= 2`):
            //             call `prove_impossible(d - 1)` (instant `CapBound`!) and write `refute.cert`!
            //           - Else write the saved `(d - 1, refute)` to `refute.cert`!
            //           - Call `solve_upper(d)` and write `strategy.cert`!
            //      THAT IS 100% EXACT, MAKES ZERO ASSUMPTIONS ABOUT THE ANSWER, AND NEVER GUESSES!
            if let Some(d_exact) = target_depth {
                let t_u = Instant::now();
                if let Some(root) = solver.solve_upper(d_exact) {
                    upper_secs = t_u.elapsed().as_secs_f64();
                    let path =
                        out_dir.join(format!("ab_{}_{}_upper_d{}.strategy.cert", p, c, d_exact));
                    let (nodes, sha) = write_strategy_cert(&game, d_exact, &root, &path)
                        .expect("write strategy cert");
                    proven_ub = Some(d_exact);
                    strat_nodes = nodes;
                    strat_cert_path = Some(path.display().to_string());
                    strat_cert_sha = Some(sha);
                } else {
                    upper_secs = t_u.elapsed().as_secs_f64();
                    eprintln!("ERROR: solve_upper({}) failed!", d_exact);
                }
                if d_exact >= 2 {
                    let t_l = Instant::now();
                    if let Some(refute_root) = solver.prove_impossible(d_exact - 1) {
                        lower_secs = t_l.elapsed().as_secs_f64();
                        let path = out_dir.join(format!(
                            "ab_{}_{}_lower_d{}.refute.cert",
                            p,
                            c,
                            d_exact - 1
                        ));
                        let (nodes, sha) =
                            write_refute_cert(&game, d_exact - 1, &refute_root, &path)
                                .expect("write refute cert");
                        proven_lb = d_exact;
                        refute_nodes = nodes;
                        refute_cert_path = Some(path.display().to_string());
                        refute_cert_sha = Some(sha);
                    } else {
                        lower_secs = t_l.elapsed().as_secs_f64();
                        eprintln!(
                            "NOTE: depth {} was actually solvable (not impossible)!",
                            d_exact - 1
                        );
                    }
                }
            } else {
                let mut d = initial_lb;
                let mut last_refute: Option<(usize, cert::RefuteNode)> = None;
                let t_l = Instant::now();
                loop {
                    if verbose {
                        eprintln!("[exact AB({},{})] testing impossibility of depth {}...", p, c, d);
                    }
                    if let Some(refute_root) = solver.prove_impossible(d) {
                        proven_lb = d + 1;
                        last_refute = Some((d, refute_root));
                        d += 1;
                    } else {
                        break;
                    }
                }
                if last_refute.is_none() && d >= 2 {
                    if let Some(refute_root) = solver.prove_impossible(d - 1) {
                        last_refute = Some((d - 1, refute_root));
                    }
                }
                lower_secs = t_l.elapsed().as_secs_f64();

                if let Some((rd, ref refute_root)) = last_refute {
                    let path = out_dir.join(format!("ab_{}_{}_lower_d{}.refute.cert", p, c, rd));
                    let (nodes, sha) = write_refute_cert(&game, rd, refute_root, &path)
                        .expect("write refute cert");
                    refute_nodes = nodes;
                    refute_cert_path = Some(path.display().to_string());
                    refute_cert_sha = Some(sha);
                }

                if verbose {
                    eprintln!("[exact AB({},{})] constructing depth-{} strategy...", p, c, d);
                }
                let t_u = Instant::now();
                let root = solver
                    .solve_upper(d)
                    .expect("solve_upper must succeed when prove_impossible returned None");
                upper_secs = t_u.elapsed().as_secs_f64();
                let path = out_dir.join(format!("ab_{}_{}_upper_d{}.strategy.cert", p, c, d));
                let (nodes, sha) =
                    write_strategy_cert(&game, d, &root, &path).expect("write strategy cert");
                proven_ub = Some(d);
                strat_nodes = nodes;
                strat_cert_path = Some(path.display().to_string());
                strat_cert_sha = Some(sha);
            }
        }
        other => {
            eprintln!("Unknown mode: {}", other);
            std::process::exit(1);
        }
    }

    let total_secs = t_total.elapsed().as_secs_f64();
    let peak_mem = peak_memory_bytes();
    let snap = solver.stats.snapshot();
    let exact_val = match proven_ub {
        Some(ub) if ub == proven_lb => Some(ub),
        _ => None,
    };

    let meta_name = match mode {
        "upper" => {
            let d = target_depth.unwrap_or(initial_lb);
            if let Some((ref fb_str, _)) = only_r1_idx {
                format!("branch_r1_{}_d{}_meta.json", fb_str, d)
            } else {
                format!("ab_{}_{}_upper_d{}_meta.json", p, c, d)
            }
        }
        "lower" => format!("ab_{}_{}_lower_d{}_meta.json", p, c, target_depth.unwrap_or(initial_lb.saturating_sub(1))),
        _ => format!("ab_{}_{}_meta.json", p, c),
    };
    let meta_path = out_dir.join(meta_name);
    let json = format!(
        r#"{{
  "p": {},
  "c": {},
  "secret_count": {},
  "nonterm_feedbacks": {},
  "mode": "{}",
  "command": "{}",
  "threads": {},
  "refute_leaf_depth": {},
  "lower_bound": {},
  "upper_bound": {},
  "exact_value": {},
  "branch_r1": {},
  "branch_upper_bound": {},
  "cap_table": {{
    "cap2_global": {},
    "cap3_global": {},
    "cap4_global": {},
    "cap5_global_ub": {}
  }},
  "timing_seconds": {{
    "capacity": {:.6},
    "lower_search": {:.6},
    "upper_search": {:.6},
    "total": {:.6}
  }},
  "peak_memory_bytes": {},
  "peak_memory_mb": {:.3},
  "stats": {{
    "states_explored": {},
    "canonical_states_stored": {},
    "memo_hits": {},
    "memo_misses": {},
    "pruned_cand_count": {},
    "pruned_info_bound": {},
    "pruned_cap_bound": {},
    "pruned_bucket_cap": {},
    "pruned_dominated": {},
    "guesses_total_before_sym": {},
    "guesses_after_sym": {},
    "base2_checks": {},
    "base3_checks": {}
  }},
  "certificates": {{
    "strategy_path": {},
    "strategy_nodes": {},
    "strategy_sha256": {},
    "refute_path": {},
    "refute_nodes": {},
    "refute_sha256": {}
  }}
}}
"#,
        p,
        c,
        game.num_codes,
        game.num_nonterm_fb,
        mode,
        raw_cmd.replace('\\', "\\\\").replace('"', "\\\""),
        threads,
        leaf_depth,
        proven_lb,
        proven_ub
            .map(|x| x.to_string())
            .unwrap_or_else(|| "null".to_string()),
        exact_val
            .map(|x| x.to_string())
            .unwrap_or_else(|| "null".to_string()),
        json_opt_str(&only_r1_idx.as_ref().map(|(s, _)| s.clone())),
        branch_ub
            .map(|x| x.to_string())
            .unwrap_or_else(|| "null".to_string()),
        cap.cap2_global,
        cap.cap3_global,
        cap.cap4_global,
        cap.cap5_global_ub,
        cap_secs,
        lower_secs,
        upper_secs,
        total_secs,
        peak_mem,
        peak_mem as f64 / (1024.0 * 1024.0),
        snap.states_explored,
        snap.canonical_states_stored,
        snap.memo_hits,
        snap.memo_misses,
        snap.pruned_cand_count,
        snap.pruned_info_bound,
        snap.pruned_cap_bound,
        snap.pruned_bucket_cap,
        snap.pruned_dominated,
        snap.guesses_total_before_sym,
        snap.guesses_after_sym,
        snap.base2_checks,
        snap.base3_checks,
        json_opt_str(&strat_cert_path),
        strat_nodes,
        json_opt_str(&strat_cert_sha),
        json_opt_str(&refute_cert_path),
        refute_nodes,
        json_opt_str(&refute_cert_sha),
    );

    let mut f = File::create(&meta_path).expect("write meta json");
    f.write_all(json.as_bytes()).expect("write meta bytes");

    println!(
        "SUMMARY AB({},{}) | N={} | LB={} | UB={:?} | EXACT={:?} | states={} | canon={} | time={:.3}s | peak_mem={:.2}MB",
        p,
        c,
        game.num_codes,
        proven_lb,
        proven_ub,
        exact_val,
        snap.states_explored,
        snap.canonical_states_stored,
        total_secs,
        peak_mem as f64 / (1024.0 * 1024.0),
    );
}

fn json_opt_str(opt: &Option<String>) -> String {
    match opt {
        Some(s) => format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
        None => "null".to_string(),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
        std::process::exit(1);
    }
    let raw_cmd = args.join(" ");
    let subcmd = args[1].as_str();
    let default_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);

    match subcmd {
        "inspect" => {
            let p: usize = parse_arg(&args, "--p")
                .expect("missing --p")
                .parse()
                .expect("invalid --p");
            let c: usize = parse_arg(&args, "--c")
                .expect("missing --c")
                .parse()
                .expect("invalid --c");
            let threads: usize = parse_arg(&args, "--threads")
                .map(|s| s.parse().expect("invalid --threads"))
                .unwrap_or(default_threads);
            cmd_inspect(p, c, threads);
        }
        "solve" => {
            let p: usize = parse_arg(&args, "--p")
                .expect("missing --p")
                .parse()
                .expect("invalid --p");
            let c: usize = parse_arg(&args, "--c")
                .expect("missing --c")
                .parse()
                .expect("invalid --c");
            let threads: usize = parse_arg(&args, "--threads")
                .map(|s| s.parse().expect("invalid --threads"))
                .unwrap_or(default_threads);
            let out_dir = PathBuf::from(
                parse_arg(&args, "--out-dir").unwrap_or_else(|| "results".to_string()),
            );
            let target_depth: Option<usize> = parse_arg(&args, "--depth")
                .map(|s| s.parse().expect("invalid --depth"));
            let mode = parse_arg(&args, "--mode").unwrap_or_else(|| "exact".to_string());
            let leaf_depth: usize = parse_arg(&args, "--leaf-depth")
                .map(|s| s.parse().expect("invalid --leaf-depth"))
                .unwrap_or(3);
            let upper_beam: usize = parse_arg(&args, "--upper-beam")
                .map(|s| s.parse().expect("invalid --upper-beam"))
                .unwrap_or(0);
            let beam_d5: Option<usize> = parse_arg(&args, "--beam-d5")
                .map(|s| s.parse().expect("invalid --beam-d5"));
            let beam_d4: Option<usize> = parse_arg(&args, "--beam-d4")
                .map(|s| s.parse().expect("invalid --beam-d4"));
            let beam_d3: Option<usize> = parse_arg(&args, "--beam-d3")
                .map(|s| s.parse().expect("invalid --beam-d3"));
            let upper_score_mode: u8 = match parse_arg(&args, "--score").as_deref() {
                None | Some("minimax") => 0,
                Some("ratio") => 1,
                Some("entropy") => 2,
                Some("hybrid") => 3,
                Some("worst-w") => 4,
                Some("mix") => 5,
                Some("cubic") => 6,
                Some(other) => {
                    eprintln!(
                        "Unknown --score '{}'; expected one of: minimax, ratio, entropy, hybrid, worst-w, mix, cubic",
                        other
                    );
                    std::process::exit(1);
                }
            };
            let only_r1 = parse_arg(&args, "--only-r1");
            let only_g2 = parse_arg(&args, "--only-g2");
            let par_mode: u8 = match parse_arg(&args, "--par-mode").as_deref() {
                None | Some("g2") => 0,
                Some("r2") => 1,
                Some("d5") => 2,
                Some(other) => {
                    eprintln!("Unknown --par-mode '{}'; expected one of: g2, r2, d5", other);
                    std::process::exit(1);
                }
            };
            let max_g2: usize = parse_arg(&args, "--max-g2")
                .map(|s| s.parse().expect("invalid --max-g2"))
                .unwrap_or(0);
            let timeout_secs: Option<f64> = parse_arg(&args, "--timeout-secs").map(|s| {
                let v: f64 = s.parse().expect("invalid --timeout-secs");
                if !v.is_finite() || v < 0.0 {
                    eprintln!("Invalid --timeout-secs '{}': must be finite and >= 0", s);
                    std::process::exit(1);
                }
                v
            });
            let verbose = !has_flag(&args, "--quiet");
            cmd_solve(SolveCliOpts {
                p,
                c,
                threads,
                out_dir,
                target_depth,
                mode,
                leaf_depth,
                upper_beam,
                beam_d5,
                beam_d4,
                beam_d3,
                upper_score_mode,
                only_r1,
                only_g2,
                par_mode,
                max_g2,
                timeout_secs,
                verbose,
                raw_cmd,
            });
        }
        _ => {
            usage();
            std::process::exit(1);
        }
    }
}
