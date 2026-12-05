import ABVerify.CompactOrbitFirstGuessData

set_option maxRecDepth 1000000

set_option maxHeartbeats 0



namespace ABVerify



private theorem ab510RootResponsePossibleOfWitness (s : Code 5 10) (sc : Score)
    (hne : s ≠ cap3CanonicalRoot)
    (hfb : feedback cap3CanonicalRoot s = sc) :
    contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot sc = true := by
  apply contextualResponsePossibleB_eq_true_iff.mpr
  refine ⟨s, mem_allCodes s, ?_, hne, hfb⟩
  simp [compatibleWithHistory]

private theorem ab510RootResponsePossible_4_0 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (4,0) = true := by
  let s : Code 5 10 := ⟨[0,1,2,3,5], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (4,0) (by decide) (by decide)
private theorem ab510RootResponsePossible_3_2 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (3,2) = true := by
  let s : Code 5 10 := ⟨[0,1,2,4,3], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (3,2) (by decide) (by decide)
private theorem ab510RootResponsePossible_3_1 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (3,1) = true := by
  let s : Code 5 10 := ⟨[0,1,2,4,5], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (3,1) (by decide) (by decide)
private theorem ab510RootResponsePossible_3_0 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (3,0) = true := by
  let s : Code 5 10 := ⟨[0,1,2,5,6], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (3,0) (by decide) (by decide)
private theorem ab510RootResponsePossible_2_3 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (2,3) = true := by
  let s : Code 5 10 := ⟨[0,1,3,4,2], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (2,3) (by decide) (by decide)
private theorem ab510RootResponsePossible_2_2 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (2,2) = true := by
  let s : Code 5 10 := ⟨[0,1,3,2,5], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (2,2) (by decide) (by decide)
private theorem ab510RootResponsePossible_2_1 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (2,1) = true := by
  let s : Code 5 10 := ⟨[0,1,3,5,6], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (2,1) (by decide) (by decide)
private theorem ab510RootResponsePossible_2_0 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (2,0) = true := by
  let s : Code 5 10 := ⟨[0,1,5,6,7], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (2,0) (by decide) (by decide)
private theorem ab510RootResponsePossible_1_4 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (1,4) = true := by
  let s : Code 5 10 := ⟨[0,2,1,4,3], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (1,4) (by decide) (by decide)
private theorem ab510RootResponsePossible_1_3 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (1,3) = true := by
  let s : Code 5 10 := ⟨[0,2,1,4,5], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (1,3) (by decide) (by decide)
private theorem ab510RootResponsePossible_1_2 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (1,2) = true := by
  let s : Code 5 10 := ⟨[0,2,1,5,6], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (1,2) (by decide) (by decide)
private theorem ab510RootResponsePossible_1_1 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (1,1) = true := by
  let s : Code 5 10 := ⟨[0,2,5,6,7], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (1,1) (by decide) (by decide)
private theorem ab510RootResponsePossible_1_0 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (1,0) = true := by
  let s : Code 5 10 := ⟨[0,5,6,7,8], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (1,0) (by decide) (by decide)
private theorem ab510RootResponsePossible_0_5 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (0,5) = true := by
  let s : Code 5 10 := ⟨[1,0,3,4,2], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (0,5) (by decide) (by decide)
private theorem ab510RootResponsePossible_0_4 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (0,4) = true := by
  let s : Code 5 10 := ⟨[1,0,3,2,5], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (0,4) (by decide) (by decide)
private theorem ab510RootResponsePossible_0_3 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (0,3) = true := by
  let s : Code 5 10 := ⟨[1,0,3,5,6], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (0,3) (by decide) (by decide)
private theorem ab510RootResponsePossible_0_2 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (0,2) = true := by
  let s : Code 5 10 := ⟨[1,0,5,6,7], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (0,2) (by decide) (by decide)
private theorem ab510RootResponsePossible_0_1 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (0,1) = true := by
  let s : Code 5 10 := ⟨[1,5,6,7,8], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (0,1) (by decide) (by decide)
private theorem ab510RootResponsePossible_0_0 : contextualResponsePossibleB ([] : History 5 10) cap3CanonicalRoot (0,0) = true := by
  let s : Code 5 10 := ⟨[5,6,7,8,9], by decide, by decide⟩
  exact ab510RootResponsePossibleOfWitness s (0,0) (by decide) (by decide)

private theorem ab510ValidNonWinScores_exact :
    validNonWinScores 5 10 =
      [(4,0),(3,2),(3,1),(3,0),(2,3),(2,2),(2,1),(2,0),(1,4),(1,3),(1,2),(1,1),(1,0),(0,5),(0,4),(0,3),(0,2),(0,1),(0,0)] := by
  decide

theorem ab510RootResponseScores :
    contextualResponseScores ([] : History 5 10) cap3CanonicalRoot =
      validNonWinScores 5 10 := by
  unfold contextualResponseScores
  rw [ab510ValidNonWinScores_exact]
  simp only [filterTrue, ab510RootResponsePossible_4_0, ab510RootResponsePossible_3_2,
    ab510RootResponsePossible_3_1, ab510RootResponsePossible_3_0,
    ab510RootResponsePossible_2_3, ab510RootResponsePossible_2_2,
    ab510RootResponsePossible_2_1, ab510RootResponsePossible_2_0,
    ab510RootResponsePossible_1_4, ab510RootResponsePossible_1_3,
    ab510RootResponsePossible_1_2, ab510RootResponsePossible_1_1,
    ab510RootResponsePossible_1_0, ab510RootResponsePossible_0_5,
    ab510RootResponsePossible_0_4, ab510RootResponsePossible_0_3,
    ab510RootResponsePossible_0_2, ab510RootResponsePossible_0_1,
    ab510RootResponsePossible_0_0, if_pos]

end ABVerify
