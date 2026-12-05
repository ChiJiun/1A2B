import ABVerify.CompactOrbitCap2

namespace ABVerify

/-- Scan representatives once, maintaining whether a bound-attaining witness has appeared.
    The recursive call occurs exactly once at each step. -/
def compactNode7Cap2RowCheckFold (sc : Score) (C : List (Code 5 10)) (bound : Nat) :
    Bool → List (Code 5 10) → Bool
  | attained, [] => attained
  | attained, r :: rs =>
      let value := contextualGuessCapacityTwoOnePassOnCandidates
        (compactNode7HistoryAt sc) C r
      decide (value ≤ bound) &&
        compactNode7Cap2RowCheckFold sc C bound
          (attained || decide (value = bound)) rs

theorem compactNode7Cap2RowCheckFold_eq (sc : Score) (C : List (Code 5 10))
    (bound : Nat) (attained : Bool) (reps : List (Code 5 10)) :
    compactNode7Cap2RowCheckFold sc C bound attained reps =
      (allBool (fun r => decide
        (contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc) C r ≤ bound)
        ) reps &&
       (attained || anyBool (fun r => decide
        (contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc) C r = bound)
        ) reps)) := by
  induction reps generalizing attained with
  | nil => simp [compactNode7Cap2RowCheckFold, allBool, anyBool]
  | cons r rs ih =>
      let value := contextualGuessCapacityTwoOnePassOnCandidates
        (compactNode7HistoryAt sc) C r
      have htail := ih (attained || decide (value = bound))
      change (decide (value ≤ bound) &&
          compactNode7Cap2RowCheckFold sc C bound
            (attained || decide (value = bound)) rs) =
        ((decide (value ≤ bound) &&
          allBool (fun r => decide
            (contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc) C r ≤ bound)
            ) rs) &&
         (attained || (decide (value = bound) ||
          anyBool (fun r => decide
            (contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc) C r = bound)
            ) rs)))
      rw [htail]
      simp [Bool.and_assoc, Bool.or_assoc]

/-- Check both the representative upper bound and an explicit attaining representative. -/
def compactNode7Cap2RowCheck (sc : Score) (C : List (Code 5 10)) (bound : Nat) : Bool :=
  compactNode7Cap2RowCheckFold sc C bound false compactNode7Reps

theorem compactNode7Cap2RowCheck_spec (sc : Score) (C : List (Code 5 10))
    (bound : Nat) :
    compactNode7Cap2RowCheck sc C bound =
      (allBool (fun r => decide
        (contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc) C r ≤ bound)
        ) compactNode7Reps &&
       anyBool (fun r => decide
        (contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc) C r = bound)
        ) compactNode7Reps) := by
  unfold compactNode7Cap2RowCheck
  rw [compactNode7Cap2RowCheckFold_eq]
  simp

theorem compactNode7Cap2RowCheck_sound (sc : Score) (bound : Nat)
    (hcheck : compactNode7Cap2RowCheck sc
      (contextualCandidateSet (compactNode7HistoryAt sc)) bound = true) :
    contextualCapacity (compactNode7HistoryAt sc) 2 = bound := by
  rw [compactNode7Cap2RowCheck_spec] at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨hupper, hwitness⟩
  apply Nat.le_antisymm
  · apply compactNode7_contextualCapacity_two_le_of_onePass_rep_bounds sc
    intro r hr
    exact of_decide_eq_true ((allBool_eq_true_iff.mp hupper) r hr)
  · obtain ⟨r, hr, hval⟩ := anyBool_eq_true_iff.mp hwitness
    have hcapacity : contextualGuessCapacity (compactNode7HistoryAt sc) 2 r = bound := by
      rw [contextualGuessCapacity_two_eq_onePassCount
        (compactNode7HistoryAt sc) r ab510_validNonWinScores_pairwiseDistinct]
      exact of_decide_eq_true hval
    rw [contextualCapacity_eq_max_contextualGuessCapacity (compactNode7HistoryAt sc) 1]
    apply le_maximumNatList_of_mem
    exact List.mem_map.mpr ⟨r, mem_allCodes r, hcapacity⟩

/-- If a guess is incompatible with the current history, it cannot win immediately, so its
    depth-two capacity is bounded by the number of legal non-winning response scores. -/
theorem contextualGuessCapacity_two_le_of_not_compatible {p c : Nat}
    (h : History p c) (g : Code p c)
    (hbad : historyCompatibleB h g = false) :
    contextualGuessCapacity h 2 g ≤ (validNonWinScores p c).length := by
  rw [contextualGuessCapacity_two_eq_response_count]
  simp [hbad]
  have hlen : (contextualResponseScores h g).length ≤ (validNonWinScores p c).length := by
    unfold contextualResponseScores
    rw [length_filterTrue]
    exact countMatching_le_length _ _
  exact hlen

/-- For a row whose bound equals the 19-score universal bound, only history-compatible
    representative guesses can exceed it. This filtered checker computes just those rows. -/
def compactNode7Cap2CompatibleRowCheck (sc : Score) : Bool :=
  compactNode7Cap2RowCheckFold sc (contextualCandidateSet (compactNode7HistoryAt sc)) 19 false
    (filterTrue (fun r => historyCompatibleB (compactNode7HistoryAt sc) r) compactNode7Reps)

/-- The compatible-only checker still proves the exact row capacity: incompatible guesses are
    bounded generically by 19, while compatible representatives are checked with the fold. -/
theorem compactNode7Cap2CompatibleRowCheck_sound (sc : Score)
    (hcheck : compactNode7Cap2CompatibleRowCheck sc = true) :
    contextualCapacity (compactNode7HistoryAt sc) 2 = 19 := by
  have hspec := compactNode7Cap2RowCheckFold_eq sc
    (contextualCandidateSet (compactNode7HistoryAt sc)) 19 false
    (filterTrue (fun r => historyCompatibleB (compactNode7HistoryAt sc) r) compactNode7Reps)
  unfold compactNode7Cap2CompatibleRowCheck at hcheck
  rw [hspec] at hcheck
  simp only [Bool.and_eq_true, Bool.false_or] at hcheck
  rcases hcheck with ⟨hupper, hwitness⟩
  apply Nat.le_antisymm
  · apply contextualCapacity_le_of_stabilizerOrbitRepresentatives
      (hdepth := by omega) compactNode7Reps (compactNode7_orbit_coverage_at sc)
    intro r hr
    by_cases hcompat : historyCompatibleB (compactNode7HistoryAt sc) r = true
    · have hrFiltered : r ∈ filterTrue
          (fun g => historyCompatibleB (compactNode7HistoryAt sc) g)
          compactNode7Reps := mem_filterTrue.mpr ⟨hr, hcompat⟩
      have hle := (allBool_eq_true_iff.mp hupper) r hrFiltered
      rw [contextualGuessCapacity_two_eq_onePassCount
        (compactNode7HistoryAt sc) r ab510_validNonWinScores_pairwiseDistinct]
      exact of_decide_eq_true hle
    · have hbad : historyCompatibleB (compactNode7HistoryAt sc) r = false := by
        cases hx : historyCompatibleB (compactNode7HistoryAt sc) r <;> simp_all
      have hgeneric := contextualGuessCapacity_two_le_of_not_compatible
        (compactNode7HistoryAt sc) r hbad
      rw [ab510_validNonWinScores_length] at hgeneric
      exact hgeneric
  · obtain ⟨r, hrFiltered, hval⟩ := anyBool_eq_true_iff.mp hwitness
    have hr : r ∈ compactNode7Reps := (mem_filterTrue.mp hrFiltered).1
    have hcapacity : contextualGuessCapacity (compactNode7HistoryAt sc) 2 r = 19 := by
      rw [contextualGuessCapacity_two_eq_onePassCount
        (compactNode7HistoryAt sc) r ab510_validNonWinScores_pairwiseDistinct]
      exact of_decide_eq_true hval
    rw [contextualCapacity_eq_max_contextualGuessCapacity (compactNode7HistoryAt sc) 1]
    apply le_maximumNatList_of_mem
    exact List.mem_map.mpr ⟨r, mem_allCodes r, hcapacity⟩

end ABVerify
