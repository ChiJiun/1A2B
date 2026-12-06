import ABVerify.CompactOrbitCap2Table
import ABVerify.CompactOrbitFirstGuess
import ABVerify.CompactOrbitCap3RootResponses
import ABVerify.CompactOrbitCap3Canonical
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- All legal first guesses are symmetry-equivalent to `[0,1,2,3,4]`; therefore the
19-row CAP2 table gives a genuine global three-guess upper bound, not merely an arithmetic sum. -/
theorem ab510ContextualCapacity_three_le :
    contextualCapacity ([] : History 5 10) 3 ≤ 237 := by
  rw [contextualCapacity_eq_max_contextualGuessCapacity ([] : History 5 10) 2]
  apply maximumNatList_le_iff.mpr
  intro n hn
  rcases List.mem_map.mp hn with ⟨g, hg, rfl⟩
  have hcover := checkOrbitCoverageTable_sound
    (h := ([] : History 5 10)) (reps := [cap3CanonicalRoot])
    cap3CanonicalFirstGuess_orbit_coverage
  obtain ⟨r, hr, γ, _, hmap⟩ := hcover g hg
  have hrroot : r = cap3CanonicalRoot := by simpa using hr
  subst r
  exact Nat.le_of_eq <| calc
    contextualGuessCapacity ([] : History 5 10) 3 g =
        contextualGuessCapacity ([] : History 5 10) 3
          (applySym γ cap3CanonicalRoot) := by rw [hmap]
    _ = contextualGuessCapacity (mapHistorySym γ ([] : History 5 10)) 3
          (applySym γ cap3CanonicalRoot) := by rfl
    _ = contextualGuessCapacity ([] : History 5 10) 3 cap3CanonicalRoot :=
          contextualGuessCapacity_mapHistorySym_applySym γ [] 3 cap3CanonicalRoot
    _ = 237 := ab510CanonicalFirstGuess_threeGuessCapacity

/-- Every single-guess contribution is bounded by the full contextual recurrence. -/
theorem contextualGuessCapacity_le_contextualCapacity {p c : Nat}
    (h : History p c) (d : Nat) (g : Code p c) :
    contextualGuessCapacity h (d + 1) g ≤ contextualCapacity h (d + 1) := by
  cases d with
  | zero =>
      have hrec := contextualCapacity_recurrence h 0 g
      have hsum : sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) 0)
          (contextualResponseScores h g) = 0 := by
        simpa only [contextualCapacity] using
          (sumMap_const_zero (contextualResponseScores h g))
      rw [hsum] at hrec
      exact hrec
  | succ d =>
      simpa only [contextualGuessCapacity] using
        (contextualCapacity_recurrence h (d + 1) g)

/-- The canonical opening achieves the upper bound, so the global three-guess capacity is 237. -/
theorem ab510ContextualCapacity_three_eq_237 :
    contextualCapacity ([] : History 5 10) 3 = 237 := by
  apply Nat.le_antisymm
  · exact ab510ContextualCapacity_three_le
  · calc
      237 = contextualGuessCapacity ([] : History 5 10) 3 cap3CanonicalRoot :=
        ab510CanonicalFirstGuess_threeGuessCapacity.symm
      _ ≤ contextualCapacity ([] : History 5 10) 3 :=
        contextualGuessCapacity_le_contextualCapacity [] 2 cap3CanonicalRoot

#print axioms ab510ContextualCapacity_three_le
#print axioms contextualGuessCapacity_le_contextualCapacity
#print axioms ab510ContextualCapacity_three_eq_237

end ABVerify
