import ABVerify.CompactOrbitFirstGuess

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- If the canonical opening guess has an unsolvable `0A2B` bucket, symmetry transports
that same-score refutation to every legal opening guess. This is the missing root-orbit
bridge; it does not itself prove that the canonical bucket is unsolvable. -/
theorem ab510_firstGuess_bucket_transport
    (hcanonical :
      ¬ SolvableSet (filterBucket (allCodes 5 10) cap3CanonicalRoot (0, 2)) 5)
    (g : Code 5 10) (hg : g ∈ allCodes 5 10) :
    ¬ SolvableSet (filterBucket (allCodes 5 10) g (0, 2)) 5 := by
  have hcover := checkOrbitCoverageTable_sound
    (h := ([] : History 5 10)) (reps := [cap3CanonicalRoot])
    cap3CanonicalFirstGuess_orbit_coverage
  obtain ⟨r, hr, γ, _, hmap⟩ := hcover g hg
  have hrroot : r = cap3CanonicalRoot := by simpa using hr
  subst r
  apply bucket_unsolvable_of_guess_sym γ hmap ?_ hcanonical
  intro s hs
  exact mem_allCodes _

/-- Conditional integration theorem: once the external certificate's canonical `0A2B`
bucket is verified unsolvable in five further guesses, no strategy solves AB(5,10)
in six guesses, regardless of its first guess. -/
theorem ab510_no_six_guess_strategy_of_canonicalRootBucket
    (hcanonical :
      ¬ SolvableSet (filterBucket (allCodes 5 10) cap3CanonicalRoot (0, 2)) 5) :
    ¬ SolvableSet (allCodes 5 10) 6 := by
  intro hsol
  rcases hsol with ⟨σ, hσ⟩
  have hbucket := ab510_firstGuess_bucket_transport hcanonical (σ [])
    (mem_allCodes (σ []))
  exact (refute_first_guess hbucket σ rfl) hσ

#print axioms ab510_firstGuess_bucket_transport
#print axioms ab510_no_six_guess_strategy_of_canonicalRootBucket

end ABVerify
