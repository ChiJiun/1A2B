import ABVerify.AB510Cap3BranchWitness

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- Array-indexed orbit check. Converting the representative list once avoids a linear
list traversal for every witness index during kernel evaluation. -/
def checkSymOrbitPairsFast {p c : Nat} (h : History p c)
    (reps : List (Code p c))
    (pairs : List (Code p c × SymOrbitWitness p c)) : Bool :=
  let repsArray := reps.toArray
  allBool (fun pair =>
    match repsArray[pair.2.repIdx]? with
    | some r =>
        decide (mapHistorySym pair.2.symmetry h = h) &&
          decide (applySym pair.2.symmetry r = pair.1)
    | none => false) pairs

/-- The indexed checker is definitionally equivalent to the trusted list checker. -/
@[simp] theorem checkSymOrbitPairsFast_eq {p c : Nat} (h : History p c)
    (reps : List (Code p c)) (pairs : List (Code p c × SymOrbitWitness p c)) :
    checkSymOrbitPairsFast h reps pairs = checkSymOrbitPairs h reps pairs := by
  simp [checkSymOrbitPairsFast, checkSymOrbitPairs, checkSymOrbitWitness]
  rfl

theorem checkSymOrbitPairsFast_append {p c : Nat} (h : History p c)
    (reps : List (Code p c)) (xs ys : List (Code p c × SymOrbitWitness p c)) :
    checkSymOrbitPairsFast h reps (xs ++ ys) =
      (checkSymOrbitPairsFast h reps xs && checkSymOrbitPairsFast h reps ys) := by
  rw [checkSymOrbitPairsFast_eq, checkSymOrbitPairs_append]
  rw [← checkSymOrbitPairsFast_eq, ← checkSymOrbitPairsFast_eq]

theorem checkSymOrbitPairsFast_sound {p c : Nat} {h : History p c}
    {reps : List (Code p c)} {pairs : List (Code p c × SymOrbitWitness p c)}
    (hok : checkSymOrbitPairsFast h reps pairs = true) :
    ∀ pair ∈ pairs, ∃ r ∈ reps, ∃ γ : GameSym p c,
      mapHistorySym γ h = h ∧ applySym γ r = pair.1 := by
  apply checkSymOrbitPairs_sound
  simpa using hok

def checkAb510Cap3BranchWithWitnessesFast (h : History 5 10)
    (rows : List (Code 5 10 × Score))
    (coverage : List (Code 5 10 × SymOrbitWitness 5 10))
    (idsRows : List (List Nat)) : Bool :=
  decide (coverage.map Prod.fst = allCodes 5 10) &&
    (checkSymOrbitPairsFast h (rows.map Prod.fst) coverage &&
      checkAb510Cap3WitnessRows h rows idsRows)

theorem checkAb510Cap3BranchWithWitnessesFast_sound {h : History 5 10}
    {rows : List (Code 5 10 × Score)}
    {coverage : List (Code 5 10 × SymOrbitWitness 5 10)}
    {idsRows : List (List Nat)}
    (hok : checkAb510Cap3BranchWithWitnessesFast h rows coverage idsRows = true) :
    ¬ SolvableSet (contextualCandidateSet h) 4 := by
  apply checkAb510Cap3BranchWithWitnesses_sound
  simpa [checkAb510Cap3BranchWithWitnessesFast,
    checkAb510Cap3BranchWithWitnesses] using hok

#print axioms ABVerify.checkSymOrbitPairsFast_sound
#print axioms ABVerify.checkAb510Cap3BranchWithWitnessesFast_sound

end ABVerify
