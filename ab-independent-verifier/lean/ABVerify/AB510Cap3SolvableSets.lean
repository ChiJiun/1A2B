import ABVerify.CompactOrbitCap3
import ABVerify.AB510LowerCapLeaves

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- Any duplicate-free candidate list solvable within three fresh guesses has at most 237
secrets. This follows from the exact global contextual capacity, not from a raw score-count cap. -/
theorem ab510SolvableSet_three_length_le_237 {C : List (Code 5 10)}
    (hpd : PairwiseDistinct C) (hsol : SolvableSet C 3) : C.length ≤ 237 := by
  rcases hsol with ⟨σ, hσ⟩
  have hsolEmpty : ContextualSolvableSet ([] : History 5 10) C 3 := by
    refine ⟨σ, ?_⟩
    intro s hs
    simpa [solvesWithin] using hσ s hs
  have hconsistent : ∀ s ∈ C, compatibleWithHistory ([] : History 5 10) s := by
    intro s hs
    simp [compatibleWithHistory]
  have hlen := contextualSolvableSet_length_le_contextualCapacity hconsistent hpd hsolEmpty
  rw [ab510ContextualCapacity_three_eq_237] at hlen
  exact hlen

/-- A duplicate-free candidate set with more than 237 secrets cannot be solved in three
further guesses, regardless of any fixed earlier history. -/
theorem ab510ContextualSolvableSet_not_solvable_three_of_gt_237
    {h : History 5 10} {C : List (Code 5 10)}
    (hpd : PairwiseDistinct C) (hgt : 237 < C.length) :
    ¬ ContextualSolvableSet h C 3 := by
  intro hsol
  have hfresh : SolvableSet C 3 := contextualSolvableSet_to_solvableSet hsol
  have hle := ab510SolvableSet_three_length_le_237 hpd hfresh
  omega

#print axioms ab510SolvableSet_three_length_le_237
#print axioms ab510ContextualSolvableSet_not_solvable_three_of_gt_237

end ABVerify
