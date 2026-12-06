import ABVerify.CompactOrbitCap3Sum
import ABVerify.CompactOrbitCap3RootResponses

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- A generic three-guess capacity theorem from one winning guess and a 236-response sum. -/
private theorem ab510ContextualGuessCapacity_three_of_responseSum {p c : Nat}
    (h : History p c) (g : Code p c)
    (hwin : historyCompatibleB h g = true)
    (hsum : sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (1 + 1))
      (contextualResponseScores h g) = 236) :
    contextualGuessCapacity h 3 g = 237 := by
  change contextualGuessCapacity h (1 + 2) g = 237
  calc
    contextualGuessCapacity h (1 + 2) g =
        (if historyCompatibleB h g = true then 1 else 0) +
          sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) (1 + 1))
            (contextualResponseScores h g) :=
      contextualGuessCapacity_add_two_eq h g 1
    _ = (if historyCompatibleB h g = true then 1 else 0) + 236 :=
      congrArg (fun n => (if historyCompatibleB h g = true then 1 else 0) + n) hsum
    _ = 237 := by
      rw [hwin]
      change 1 + 236 = 237
      omega

/-- The canonical root's 19 feedback buckets have exact two-guess capacity 236 in total. -/
private theorem ab510CanonicalRootResponseSum :
    sumMap (fun sc => contextualCapacity
      (([] : History 5 10) ++ [(cap3CanonicalRoot, sc)]) (1 + 1))
      (contextualResponseScores ([] : History 5 10) cap3CanonicalRoot) = 236 := by
  have hsum := sumMap_congr_of_forall_mem
    (fun sc => contextualCapacity ([] ++ [(cap3CanonicalRoot, sc)]) (1 + 1))
    (fun sc => contextualCapacity [(cap3CanonicalRoot, sc)] 2)
    (validNonWinScores 5 10)
    (by
      intro sc _
      have hhist : ([] : History 5 10) ++ [(cap3CanonicalRoot, sc)] =
          [(cap3CanonicalRoot, sc)] := rfl
      have hdepth : 1 + 1 = 2 := rfl
      calc
        contextualCapacity ([] ++ [(cap3CanonicalRoot, sc)]) (1 + 1) =
            contextualCapacity [(cap3CanonicalRoot, sc)] (1 + 1) :=
          congrArg (fun hist => contextualCapacity hist (1 + 1)) hhist
        _ = contextualCapacity [(cap3CanonicalRoot, sc)] 2 :=
          congrArg (contextualCapacity [(cap3CanonicalRoot, sc)]) hdepth)
  calc
    _ = sumMap (fun sc => contextualCapacity
        (([] : History 5 10) ++ [(cap3CanonicalRoot, sc)]) (1 + 1))
        (validNonWinScores 5 10) :=
      congrArg
        (sumMap (fun sc => contextualCapacity
          (([] : History 5 10) ++ [(cap3CanonicalRoot, sc)]) (1 + 1)))
        ab510RootResponseScores
    _ = sumMap (fun sc => contextualCapacity [(cap3CanonicalRoot, sc)] 2)
        (validNonWinScores 5 10) := hsum
    _ = 236 := ab510CanonicalFirstGuess_bucketSum

/-- The canonical first guess solves 237 candidates in three guesses:
one immediate win plus the exact capacities of all 19 feedback buckets. -/
theorem ab510CanonicalFirstGuess_threeGuessCapacity :
    contextualGuessCapacity ([] : History 5 10) 3 cap3CanonicalRoot = 237 := by
  exact ab510ContextualGuessCapacity_three_of_responseSum
    ([] : History 5 10) cap3CanonicalRoot rfl ab510CanonicalRootResponseSum

end ABVerify
