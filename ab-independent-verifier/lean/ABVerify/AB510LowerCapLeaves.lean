import ABVerify.LowerChecker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- The canonical opening guess used on the lower-bound certificate path. -/
def ab510Guess01234 : Code 5 10 :=
  ⟨[0, 1, 2, 3, 4], by decide, by decide⟩

/-- The second guess on the path leading to certificate node 1. -/
def ab510Guess02567 : Code 5 10 :=
  ⟨[0, 2, 5, 6, 7], by decide, by decide⟩

/-- The two-feedback history at certificate node 0 (four further guesses remain). -/
def ab510Node0History : History 5 10 :=
  [(ab510Guess01234, (0, 2)), (ab510Guess01234, (0, 2))]

/-- The three-feedback history at certificate node 1 (three further guesses remain). -/
def ab510Node1History : History 5 10 :=
  [(ab510Guess01234, (0, 2)),
   (ab510Guess02567, (0, 2)),
   (ab510Guess01234, (0, 2))]

/-- Exact number of legal secrets still consistent with certificate node 0's history. -/
theorem ab510Node0CandidateCount :
    (contextualCandidateSet ab510Node0History).length = 7800 := by decide

/-- Exact number of legal secrets still consistent with certificate node 1's history. -/
theorem ab510Node1CandidateCount :
    (contextualCandidateSet ab510Node1History).length = 1898 := by decide

theorem ab510MaxCapThree : maxCap 5 10 3 = 381 := by
  simp [maxCap, ab510_validNonWinScores_length]

theorem ab510MaxCapFour : maxCap 5 10 4 = 7240 := by
  simp [maxCap, ab510_validNonWinScores_length]

/-- A strategy that works after a fixed history induces a fresh strategy on the same candidates. -/
theorem contextualSolvableSet_to_solvableSet {p c : Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hsol : ContextualSolvableSet h C d) : SolvableSet C d := by
  rcases hsol with ⟨σ, hσ⟩
  refine ⟨fun rest => σ (h ++ rest), ?_⟩
  intro s hs
  have hshifted : solvesFrom σ s (h ++ []) d := by
    simpa using hσ s hs
  exact (solvesFrom_shift σ s h [] d).mpr hshifted

theorem contextualSolvableSet_length_le_maxCap {p c : Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hpd : PairwiseDistinct C)
    (hsol : ContextualSolvableSet h C d) :
    C.length ≤ maxCap p c d :=
  solvableSet_length_le_maxCap hpd (contextualSolvableSet_to_solvableSet hsol)

theorem contextualSolvableSet_not_solvable_of_gt_maxCap {p c : Nat}
    {h : History p c} {C : List (Code p c)} {d : Nat}
    (hpd : PairwiseDistinct C) (hgt : maxCap p c d < C.length) :
    ¬ ContextualSolvableSet h C d := by
  intro hsol
  have hle := contextualSolvableSet_length_le_maxCap hpd hsol
  omega

theorem contextualCandidateSet_pairwiseDistinct {p c : Nat} (h : History p c) :
    PairwiseDistinct (contextualCandidateSet h) := by
  unfold contextualCandidateSet
  exact distinct_filterTrue _ (distinct_allCodes p c)

/-- Node 0 cannot be solved in its four remaining guesses. -/
theorem ab510Node0_capRefutation :
    ¬ ContextualSolvableSet ab510Node0History
      (contextualCandidateSet ab510Node0History) 4 := by
  apply contextualSolvableSet_not_solvable_of_gt_maxCap
    (contextualCandidateSet_pairwiseDistinct ab510Node0History)
  rw [ab510MaxCapFour, ab510Node0CandidateCount]
  omega

/-- Node 1 cannot be solved in its three remaining guesses. -/
theorem ab510Node1_capRefutation :
    ¬ ContextualSolvableSet ab510Node1History
      (contextualCandidateSet ab510Node1History) 3 := by
  apply contextualSolvableSet_not_solvable_of_gt_maxCap
    (contextualCandidateSet_pairwiseDistinct ab510Node1History)
  rw [ab510MaxCapThree, ab510Node1CandidateCount]
  omega

#print axioms ab510Node0CandidateCount
#print axioms ab510Node1CandidateCount
#print axioms contextualSolvableSet_to_solvableSet
#print axioms ab510Node0_capRefutation
#print axioms ab510Node1_capRefutation

end ABVerify
