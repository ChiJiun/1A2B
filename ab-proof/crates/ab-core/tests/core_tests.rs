use ab_core::symmetry::{canonicalize_candidate_set, Perm, Stabilizer};
use ab_core::{BitSet, CapacityTable, Game};

#[test]
fn code_enumeration_and_ranking_roundtrip() {
    for (p, c) in [(1, 1), (1, 4), (2, 3), (2, 5), (3, 3), (3, 5), (4, 6), (5, 5), (5, 6)] {
        let g = Game::new(p, c);
        for id in 0..g.num_codes as u32 {
            let code = g.code(id);
            assert_eq!(g.code_to_id(code), id, "rank mismatch for AB({},{}) id={}", p, c, id);
            // Check distinct symbols
            let mut seen = vec![false; c];
            for &sym in code {
                assert!((sym as usize) < c);
                assert!(!seen[sym as usize]);
                seen[sym as usize] = true;
            }
        }
    }
}

#[test]
fn packed_feedback_matches_slice_feedback() {
    for (p, c) in [(1, 3), (2, 4), (3, 5), (4, 6), (5, 5), (5, 6)] {
        let g = Game::new(p, c);
        assert!(g.use_packed);
        let step = (g.num_codes / 60).max(1);
        for gi in (0..g.num_codes).step_by(step) {
            for si in (0..g.num_codes).step_by(step) {
                let fb_packed = g.feedback(gi as u32, si as u32);
                let fb_slice = ab_core::game::compute_feedback_slice(g.code(gi as u32), g.code(si as u32));
                assert_eq!(fb_packed, fb_slice);
            }
        }
    }
}

#[test]
fn symmetry_preserves_feedback_and_stabilizer_partitions_all_codes() {
    let g = Game::new(5, 7);
    let perm = Perm {
        sigma: vec![3, 6, 0, 5, 1, 4, 2],
        rho: vec![2, 4, 0, 3, 1],
    };
    assert!(perm.is_valid(5, 7));
    let inv = perm.inverse();
    assert_eq!(perm.compose(&inv), Perm::identity(5, 7));

    for gi in (0..g.num_codes).step_by(97) {
        for si in (0..g.num_codes).step_by(131) {
            let f1 = g.feedback(gi as u32, si as u32);
            let gi2 = perm.apply_id(&g, gi as u32);
            let si2 = perm.apply_id(&g, si as u32);
            let f2 = g.feedback(gi2, si2);
            assert_eq!(f1, f2);
        }
    }

    // Stabilizer of [0] and [0, g2]
    let stab1 = Stabilizer::from_history(&g, &[0]);
    let reps1 = stab1.orbit_reps_with_sizes(&g);
    let sum1: u32 = reps1.iter().map(|r| r.size).sum();
    assert_eq!(sum1 as usize, g.num_codes);
    assert_eq!(reps1.len(), stab1.orbit_reps(&g).len());

    // Verify orbit_of matches orbit sizes and disjointness
    let mut covered = BitSet::empty(g.num_codes);
    for r in &reps1 {
        let orb = stab1.orbit_of(&g, r.rep);
        assert_eq!(orb.len() as u32, r.size);
        for id in orb {
            assert!(!covered.contains(id as usize));
            covered.insert(id as usize);
        }
    }
    assert_eq!(covered.count(), g.num_codes);

    // Stabilizer of 2 guesses
    let g2 = reps1[reps1.len() / 2].rep;
    let stab2 = Stabilizer::from_history(&g, &[0, g2]);
    let reps2 = stab2.orbit_reps_with_sizes(&g);
    let sum2: u32 = reps2.iter().map(|r| r.size).sum();
    assert_eq!(sum2 as usize, g.num_codes);
    assert_eq!(reps2.len(), stab2.orbit_reps(&g).len());
}

#[test]
fn canonical_state_is_isomorphic_and_invariant() {
    let g = Game::new(4, 6);
    let all: Vec<u32> = (0..g.num_codes as u32).collect();
    let b1 = g.filter_candidates(0, g.parse_feedback("1A2B").unwrap(), &all);
    let b2 = g.filter_candidates(10, g.parse_feedback("0A2B").unwrap(), &b1);
    assert!(!b2.is_empty() && b2.len() <= 128);

    let perm = Perm {
        sigma: vec![4, 1, 5, 0, 3, 2],
        rho: vec![3, 1, 0, 2],
    };
    let b2_img = perm.apply_set_sorted(&g, &b2);
    let (c1, t1) = canonicalize_candidate_set(&g, &b2);
    let (c2, t2) = canonicalize_candidate_set(&g, &b2_img);
    assert_eq!(t1.apply_set_sorted(&g, &b2), c1);
    assert_eq!(t2.apply_set_sorted(&g, &b2_img), c2);
    assert_eq!(c1, c2);
}

#[test]
fn capacity_table_small_sanity() {
    let g = Game::new(3, 4);
    let cap = CapacityTable::compute(&g, 2);
    assert_eq!(cap.cap2_global, g.num_nonterm_fb + 1);
    assert!(cap.cap3_global <= g.num_codes);
    assert!(cap.cap4_global <= g.num_codes);
}
