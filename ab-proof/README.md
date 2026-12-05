# `ab-proof`: Computer-Assisted Proof Framework for Generalized `AB(p, c)` without Repetition

Zero-dependency Rust workspace + independent Python reference implementation for establishing exact worst-case bounds and independently verifiable certificates for Generalized Bulls and Cows / Mastermind without repetition, `AB(p, c)`.

## Crate Layout

- `crates/ab-core`: Generalized `AB(p, c)` game engine (`1 <= p <= c <= 32`), branchless 64-bit SWAR packed feedback (`p <= 12, c <= 16`), compact `BitSet`, `S_c × S_p` symmetry & exact stabilizer factorization `Stab(H) = H_pos × Sym(Unused)`, canonical state representation, exact/sound capacity hierarchy (`cap_2`..`cap_5_ub`), pure-Rust FIPS 180-4 SHA-256.
- `crates/ab-solver`: Exact feasibility searcher (`solve(state, remaining_depth)`), soundness-proven pruning, canonical-state memoization, multi-threaded search, machine-readable strategy (`*.strategy.cert`) and refutation DAG (`*.refute.cert`) certificate emitters, OS peak-memory & metadata JSON logger.
- `crates/ab-verifier`: **Zero-dependency standalone verifier** (does not depend on `ab-core` or `ab-solver`). Re-implements enumeration, feedback, stabilizers, capacity bounds, full secret replay for upper bounds, and DAG + orbit-coverage + isomorphism verification for lower bounds from scratch.
- `reference/ab_ref.py`: Independent textbook Python reference implementation (`itertools.permutations`) for cross-checking enumeration, feedback, partitions, `AB(5, 9)` clues, and brute-force small exact values.

## Build & Reproduce

```powershell
# Build with native POPCNT/SIMD instructions (zero external crates)
$env:RUSTFLAGS = "-C target-cpu=native"
cargo build --release --workspace
cargo test -p ab-core --release

# Independent Python reference verification
python reference/ab_ref.py ab59_clues
python reference/ab_ref.py small_exact

# Inspect structure & capacities for any (p, c)
ab-solver inspect --p 5 --c 9 --threads 12

# Prove exact value or upper/lower bounds
ab-solver solve --p 5 --c 5 --threads 12 --out-dir results/ab_5_5 --mode exact --leaf-depth 2
ab-solver solve --p 5 --c 9 --threads 12 --out-dir results/ab_5_9 --mode lower --depth 6 --leaf-depth 3
ab-solver solve --p 5 --c 9 --threads 12 --out-dir results/ab_5_9 --mode upper --depth 7

# Independently verify certificates (recomputes all rules & candidate sets from scratch)
ab-verifier verify-upper results/ab_5_9/ab_5_9_upper_d7.strategy.cert
ab-verifier verify-lower results/ab_5_9/ab_5_9_lower_d6.refute.cert --threads 12
```

See [REPORT.md](REPORT.md) for the full mathematical formulation, soundness proofs, verified benchmark tables (`AB(5, 5)` through `AB(5, 11)` and `AB(1..4, c)`), certificate checksums, and theoretical analysis.
