import ABVerify.AB510Cap3SolvableSets
import ABVerify.CompactOrbit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- Check that every representative guess has a response bucket larger than the exact
three-guess capacity. -/
def checkAb510Cap3RepresentativeBuckets (h : History 5 10)
    (rows : List (Code 5 10 × Score)) : Bool :=
  allBool (fun row => decide
    (237 < (filterBucket (contextualCandidateSet h) row.1 row.2).length)) rows

/-- A CAP3-aware depth-four branch certificate. The representative rows contain one
refuting response per guess orbit; `coverage` gives a checked symmetry witness for every
legal guess in the history stabilizer. -/
def checkAb510Cap3Branch (h : History 5 10)
    (rows : List (Code 5 10 × Score))
    (coverage : List (Code 5 10 × SymOrbitWitness 5 10)) : Bool :=
  decide (coverage.map Prod.fst = allCodes 5 10) &&
    (checkSymOrbitPairs h (rows.map Prod.fst) coverage &&
      checkAb510Cap3RepresentativeBuckets h rows)

/-- Soundness for a CAP3-aware depth-four branch: each representative has a response bucket
of size >237, hence that bucket cannot be solved in three guesses; history-fixing symmetries
transfer the refutation to every legal first guess. -/
theorem checkAb510Cap3Branch_sound {h : History 5 10}
    {rows : List (Code 5 10 × Score)}
    {coverage : List (Code 5 10 × SymOrbitWitness 5 10)}
    (hok : checkAb510Cap3Branch h rows coverage = true) :
    ¬ SolvableSet (contextualCandidateSet h) 4 := by
  unfold checkAb510Cap3Branch at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hcodes, ⟨horbits, hbuckets⟩⟩
  intro hsol
  rcases hsol with ⟨σ, hσ⟩
  let g := σ []
  have hg : g ∈ allCodes 5 10 := mem_allCodes g
  have hg' : g ∈ coverage.map Prod.fst := by rw [hcodes]; exact hg
  rcases List.mem_map.mp hg' with ⟨pair, hpair, hfst⟩
  cases pair with
  | mk g' w =>
    change g' = g at hfst
    subst g'
    obtain ⟨r, hr, γ, hfixed, hmap⟩ :=
      checkSymOrbitPairs_sound horbits (g, w) hpair
    rcases List.mem_map.mp hr with ⟨row, hrow, hrowfst⟩
    cases row with
    | mk r' sc =>
      change r' = r at hrowfst
      subst r'
      have hgt := (allBool_eq_true_iff.mp hbuckets) (r, sc) hrow
      simp only [decide_eq_true_eq] at hgt
      have hunsolRep :
          ¬ SolvableSet (filterBucket (contextualCandidateSet h) r sc) 3 := by
        intro hsolRep
        have hle := ab510SolvableSet_three_length_le_237
          (distinct_filterTrue _ (contextualCandidateSet_pairwiseDistinct h)) hsolRep
        have hle' :
            (filterBucket (contextualCandidateSet h) r sc).length ≤ 237 := by
          simpa [filterBucket] using hle
        exact (Nat.not_lt_of_ge hle') hgt
      have hstab : ∀ s ∈ filterBucket (contextualCandidateSet h) r sc,
          applySym γ s ∈ contextualCandidateSet h := by
        intro s hs
        have hsCompat : compatibleWithHistory h s :=
          mem_contextualCandidateSet_iff.mp (mem_filterTrue.mp hs).1
        have hsymCompat : compatibleWithHistory h (applySym γ s) :=
          (compatibleWithHistory_applySym_iff_of_fixedHistory γ hfixed).2 hsCompat
        exact mem_contextualCandidateSet_iff.mpr hsymCompat
      have hunsol := bucket_unsolvable_of_guess_sym γ hmap hstab hunsolRep
      exact refute_first_guess hunsol σ rfl hσ

#print axioms checkAb510Cap3Branch_sound

end ABVerify
