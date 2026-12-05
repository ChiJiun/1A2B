import ABVerify.CompactOrbitNode7

namespace ABVerify

/-- The history used by the compact node-7 certificate, with its feedback score varied. -/
def compactNode7HistoryAt (sc : Score) : History 5 10 :=
  match parseCode 5 10 [0, 1, 2, 3, 4] with
  | some g => [(g, sc)]
  | none => []

/-- Every symmetry witnessing node-7 coverage fixes the first guess, not merely its score.
    Thus the same typed stabilizer witnesses preserve a first-guess history for any score. -/
theorem compactNode7_orbit_witness_fixes_root {γ : GameSym 5 10}
    (hfixed : mapHistorySym γ compactNode7History = compactNode7History) :
    ∀ sc, mapHistorySym γ (compactNode7HistoryAt sc) = compactNode7HistoryAt sc := by
  cases hroot : parseCode 5 10 [0, 1, 2, 3, 4] with
  | none =>
    exact False.elim (compactNode7_root_guess_parses hroot)
  | some root =>
    have hfixed' : mapHistorySym γ [(root, (0, 2))] = [(root, (0, 2))] := by
      simpa [compactNode7History, hroot] using hfixed
    have hrootSym : applySym γ root = root := by
      simpa [mapHistorySym] using hfixed'
    intro sc
    simp [compactNode7HistoryAt, hroot, mapHistorySym, hrootSym]

/-- The checked 36-representative orbit cover applies to every feedback bucket after the
    canonical first guess, because its witnesses fix that guess and leave scores unchanged. -/
theorem compactNode7_orbit_coverage_at (sc : Score) :
    ∀ g ∈ allCodes 5 10,
      ∃ r ∈ compactNode7Reps, ∃ γ : GameSym 5 10,
        mapHistorySym γ (compactNode7HistoryAt sc) = compactNode7HistoryAt sc ∧
          applySym γ r = g := by
  intro g hg
  obtain ⟨r, hr, γ, hfixed, hmap⟩ := compactNode7_orbit_coverage g hg
  exact ⟨r, hr, γ, compactNode7_orbit_witness_fixes_root hfixed sc, hmap⟩

/-- Summing a constant one over a finite list yields its length. -/
theorem sumMap_one_eq_length {α : Type} (xs : List α) :
    sumMap (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [sumMap, ih]; omega

/-- Test one response by scanning an already history-filtered candidate list. -/
def contextualResponsePossibleOn {p c : Nat} (C : List (Code p c))
    (g : Code p c) (sc : Score) : Bool :=
  anyBool (fun s => decide (s ≠ g) && decide (feedback g s = sc)) C

/-- The candidate-list scan is equivalent to the general history-aware response oracle. -/
theorem contextualResponsePossibleB_eq_candidateScan {p c : Nat}
    (h : History p c) (g : Code p c) (sc : Score) :
    contextualResponsePossibleB h g sc =
      contextualResponsePossibleOn (contextualCandidateSet h) g sc := by
  have hiff : contextualResponsePossibleB h g sc = true ↔
      contextualResponsePossibleOn (contextualCandidateSet h) g sc = true := by
    rw [contextualResponsePossibleB_eq_true_iff,
      contextualResponsePossibleOn, anyBool_eq_true_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hs, hcompat, hne, hfb⟩
      exact ⟨s, mem_contextualCandidateSet_iff.mpr hcompat, hne, hfb⟩
    · rintro ⟨s, hs, hne, hfb⟩
      exact ⟨s, mem_allCodes s, mem_contextualCandidateSet_iff.mp hs, hne, hfb⟩
  cases hleft : contextualResponsePossibleB h g sc with
  | false =>
    cases hright : contextualResponsePossibleOn (contextualCandidateSet h) g sc with
    | false => rfl
    | true =>
      have hbad := hiff
      rw [hleft, hright] at hbad
      simp at hbad
  | true =>
    cases hright : contextualResponsePossibleOn (contextualCandidateSet h) g sc with
    | false =>
      have hbad := hiff
      rw [hleft, hright] at hbad
      simp at hbad
    | true => rfl

/-- Response scores computed from an already filtered candidate list. -/
def contextualResponseScoresOnCandidates {p c : Nat} (C : List (Code p c))
    (g : Code p c) : List Score :=
  filterTrue (fun sc => contextualResponsePossibleOn C g sc)
    (validNonWinScores p c)

/-- Fast CAP2 response list: filter the history-compatible candidates once, then reuse them. -/
def contextualResponseScoresFast {p c : Nat} (h : History p c) (g : Code p c) :
    List Score :=
  let candidates := contextualCandidateSet h
  contextualResponseScoresOnCandidates candidates g

/-- Filtering a list depends only on the pointwise values of its boolean predicate. -/
theorem filterTrue_congr_of_pointwise_eq {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x, p x = q x) : filterTrue p xs = filterTrue q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => simp [filterTrue, hp, hq, ih]
      | true =>
        have hbad := h x
        rw [hp, hq] at hbad
        cases hbad
    | true =>
      cases hq : q x with
      | false =>
        have hbad := h x
        rw [hp, hq] at hbad
        cases hbad
      | true => simp [filterTrue, hp, hq, ih]

/-- The fast candidate-list implementation returns exactly the original ordered response list. -/
theorem contextualResponseScoresOnCandidates_eq {p c : Nat}
    (h : History p c) (g : Code p c) :
    contextualResponseScoresOnCandidates (contextualCandidateSet h) g =
      contextualResponseScores h g := by
  unfold contextualResponseScoresOnCandidates contextualResponseScores
  apply filterTrue_congr_of_pointwise_eq
  intro sc
  exact (contextualResponsePossibleB_eq_candidateScan h g sc).symm

/-- The fast history-indexed implementation agrees with the general response list. -/
theorem contextualResponseScoresFast_eq {p c : Nat}
    (h : History p c) (g : Code p c) :
    contextualResponseScoresFast h g = contextualResponseScores h g := by
  simpa [contextualResponseScoresFast] using contextualResponseScoresOnCandidates_eq h g

/-- With two guesses remaining, a fixed guess solves its immediate win (if any) plus
    exactly one secret for every distinct possible non-winning feedback. -/
theorem contextualGuessCapacity_two_eq_response_count {p c : Nat}
    (h : History p c) (g : Code p c) :
    contextualGuessCapacity h 2 g =
      (if historyCompatibleB h g then 1 else 0) +
        (contextualResponseScores h g).length := by
  change (if historyCompatibleB h g then 1 else 0) +
      sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) 1)
        (contextualResponseScores h g) =
      (if historyCompatibleB h g then 1 else 0) +
        (contextualResponseScores h g).length
  have hchild : ∀ sc ∈ contextualResponseScores h g,
      contextualCapacity (h ++ [(g, sc)]) 1 = 1 := by
    intro sc hsc
    rcases (mem_contextualResponseScores_iff_candidateSet.mp hsc).2 with
      ⟨s, hs, hne, hfb⟩
    have hcompat : compatibleWithHistory (h ++ [(g, sc)]) s := by
      rw [compatibleWithHistory_append_single]
      exact ⟨mem_contextualCandidateSet_iff.mp hs, hfb⟩
    have htest : historyCompatibleB (h ++ [(g, sc)]) s = true :=
      historyCompatibleB_eq_true hcompat
    have hge : 1 ≤ contextualCapacity (h ++ [(g, sc)]) 1 := by
      change 1 ≤ maximumNatList ((allCodes p c).map fun x =>
        if historyCompatibleB (h ++ [(g, sc)]) x then 1 else 0)
      apply le_maximumNatList_of_mem
      apply List.mem_map.mpr
      exact ⟨s, mem_allCodes s, by simp [htest]⟩
    exact Nat.le_antisymm (contextualCapacity_one_le _) hge
  have hsum :
      sumMap (fun sc => contextualCapacity (h ++ [(g, sc)]) 1)
        (contextualResponseScores h g) =
      sumMap (fun _ => 1) (contextualResponseScores h g) :=
    sumMap_congr_of_forall_mem _ _ _ hchild
  rw [hsum, sumMap_one_eq_length]

/-- The depth-two count evaluated against a shared, prefiltered candidate list. -/
def contextualGuessCapacityTwoOnCandidates {p c : Nat} (h : History p c)
    (C : List (Code p c)) (g : Code p c) : Nat :=
  (if historyCompatibleB h g then 1 else 0) +
    (contextualResponseScoresOnCandidates C g).length

/-- The shared-candidate count is exactly the history-dependent capacity recurrence at depth 2. -/
theorem contextualGuessCapacity_two_eq_candidateCount {p c : Nat}
    (h : History p c) (g : Code p c) :
    contextualGuessCapacity h 2 g =
      contextualGuessCapacityTwoOnCandidates h (contextualCandidateSet h) g := by
  rw [contextualGuessCapacity_two_eq_response_count]
  unfold contextualGuessCapacityTwoOnCandidates
  rw [← contextualResponseScoresOnCandidates_eq]

/-- A finite representative check using the fast candidate-list counter suffices for the
    complete contextual capacity after any first feedback score. -/
theorem compactNode7_contextualCapacity_two_le_of_candidate_rep_bounds
    (sc : Score) {bound : Nat}
    (hreps : ∀ r ∈ compactNode7Reps,
      contextualGuessCapacityTwoOnCandidates (compactNode7HistoryAt sc)
        (contextualCandidateSet (compactNode7HistoryAt sc)) r ≤ bound) :
    contextualCapacity (compactNode7HistoryAt sc) 2 ≤ bound := by
  apply contextualCapacity_le_of_stabilizerOrbitRepresentatives
    (hdepth := by omega) compactNode7Reps (compactNode7_orbit_coverage_at sc)
  intro r hr
  rw [contextualGuessCapacity_two_eq_candidateCount]
  exact hreps r hr

/-- If every representative guess meets a bound at a one-feedback history, the stabilizer
    orbit theorem transfers that bound to the complete contextual capacity. -/
theorem compactNode7_contextualCapacity_two_le_of_rep_bounds (sc : Score) {bound : Nat}
    (hreps : ∀ r ∈ compactNode7Reps,
      contextualGuessCapacity (compactNode7HistoryAt sc) 2 r ≤ bound) :
    contextualCapacity (compactNode7HistoryAt sc) 2 ≤ bound := by
  exact contextualCapacity_le_of_stabilizerOrbitRepresentatives
    (hdepth := by omega) compactNode7Reps (compactNode7_orbit_coverage_at sc) hreps

/-- Scan the candidate list once, retaining only the first occurrence of each non-winning
    feedback score. The list is accumulated in reverse candidate order. -/
def candidateFeedbackScores {p c : Nat} (g : Code p c) : List (Code p c) → List Score
  | [] => []
  | s :: ss =>
      let rest := candidateFeedbackScores g ss
      if s = g then rest else
        if feedback g s ∈ rest then rest else feedback g s :: rest

/-- A score occurs in the one-pass result exactly when a non-guess candidate produces it. -/
theorem mem_candidateFeedbackScores {p c : Nat} (g : Code p c)
    (C : List (Code p c)) (sc : Score) :
    sc ∈ candidateFeedbackScores g C ↔
      ∃ s ∈ C, s ≠ g ∧ feedback g s = sc := by
  induction C with
  | nil => simp [candidateFeedbackScores]
  | cons s ss ih =>
    by_cases hsg : s = g
    · simp [candidateFeedbackScores, hsg, ih]
    · by_cases hseen : feedback g s ∈ candidateFeedbackScores g ss
      · simp only [candidateFeedbackScores, if_neg hsg, if_pos hseen]
        constructor
        · intro hm
          rcases ih.mp hm with ⟨t, ht, htne, htfb⟩
          exact ⟨t, List.mem_cons_of_mem _ ht, htne, htfb⟩
        · rintro ⟨t, ht, htne, htfb⟩
          cases ht with
          | head =>
            have hmem : sc ∈ candidateFeedbackScores g ss := by
              rw [← htfb]
              exact hseen
            exact ih.mpr (ih.mp hmem)
          | tail _ htail => exact ih.mpr ⟨t, htail, htne, htfb⟩
      · simp only [candidateFeedbackScores, if_neg hsg, if_neg hseen]
        constructor
        · intro hm
          cases hm with
          | head => exact ⟨s, List.Mem.head _, hsg, rfl⟩
          | tail _ htail =>
            rcases ih.mp htail with ⟨t, ht, htne, htfb⟩
            exact ⟨t, List.mem_cons_of_mem _ ht, htne, htfb⟩
        · rintro ⟨t, ht, htne, htfb⟩
          cases ht with
          | head =>
            cases htfb
            exact List.Mem.head _
          | tail _ htail =>
            exact List.Mem.tail _ (ih.mpr ⟨t, htail, htne, htfb⟩)

/-- The one-pass result has no repeated score, independent of candidate-list repetitions. -/
theorem pairwiseDistinct_candidateFeedbackScores {p c : Nat}
    (g : Code p c) (C : List (Code p c)) :
    PairwiseDistinct (candidateFeedbackScores g C) := by
  induction C with
  | nil => exact .nil
  | cons s ss ih =>
    by_cases hsg : s = g
    · simpa [candidateFeedbackScores, hsg] using ih
    · by_cases hseen : feedback g s ∈ candidateFeedbackScores g ss
      · simpa [candidateFeedbackScores, hsg, hseen] using ih
      · have hcons : PairwiseDistinct (feedback g s :: candidateFeedbackScores g ss) :=
          PairwiseDistinct.cons (by
            intro y hy heq
            subst y
            exact hseen hy) ih
        simpa [candidateFeedbackScores, hsg, hseen] using hcons

theorem pairwiseDistinct_toListNodup {α : Type} {xs : List α}
    (h : PairwiseDistinct xs) : xs.Nodup := by
  induction h with
  | nil => simp
  | @cons x xs hne htail ih =>
      simp only [List.nodup_cons]
      constructor
      · intro hx
        exact hne x hx rfl
      · exact ih

/-- The one-pass output contains exactly the response scores in the original recurrence. -/
theorem candidateFeedbackScores_length_eq_responseScores {p c : Nat}
    (h : History p c) (g : Code p c)
    (hvalid : PairwiseDistinct (validNonWinScores p c)) :
    (candidateFeedbackScores g (contextualCandidateSet h)).length =
      (contextualResponseScores h g).length := by
  have hmem : ∀ sc, sc ∈ candidateFeedbackScores g (contextualCandidateSet h) ↔
      sc ∈ contextualResponseScores h g := by
    intro sc
    constructor
    · intro hscan
      rcases (mem_candidateFeedbackScores g _ sc).mp hscan with
        ⟨s, hs, hne, hfb⟩
      have hv : feedback g s ∈ validNonWinScores p c :=
        feedback_mem_validNonWinScores hne
      rw [hfb] at hv
      exact mem_contextualResponseScores_iff_candidateSet.mpr
        ⟨hv, s, hs, hne, hfb⟩
    · intro hresponse
      rcases mem_contextualResponseScores_iff_candidateSet.mp hresponse with
        ⟨_, s, hs, hne, hfb⟩
      exact (mem_candidateFeedbackScores g _ sc).mpr ⟨s, hs, hne, hfb⟩
  have hscanNodup := pairwiseDistinct_toListNodup
    (pairwiseDistinct_candidateFeedbackScores g (contextualCandidateSet h))
  have hresponsePD : PairwiseDistinct (contextualResponseScores h g) := by
    unfold contextualResponseScores
    exact distinct_filterTrue _ hvalid
  have hresponseNodup := pairwiseDistinct_toListNodup hresponsePD
  have hperm : List.Perm (candidateFeedbackScores g (contextualCandidateSet h))
      (contextualResponseScores h g) :=
    (List.perm_ext_iff_of_nodup hscanNodup hresponseNodup).2 hmem
  exact hperm.length_eq

/-- Shared-candidate CAP2 count using one candidate scan rather than one full scan per score. -/
def contextualGuessCapacityTwoOnePassOnCandidates {p c : Nat} (h : History p c)
    (C : List (Code p c)) (g : Code p c) : Nat :=
  (if historyCompatibleB h g then 1 else 0) + (candidateFeedbackScores g C).length

/-- Under distinct legal scores, the one-pass candidate count is exactly the depth-two
    history-dependent capacity recurrence. -/
theorem contextualGuessCapacity_two_eq_onePassCount {p c : Nat}
    (h : History p c) (g : Code p c)
    (hvalid : PairwiseDistinct (validNonWinScores p c)) :
    contextualGuessCapacity h 2 g =
      contextualGuessCapacityTwoOnePassOnCandidates h (contextualCandidateSet h) g := by
  rw [contextualGuessCapacity_two_eq_response_count]
  unfold contextualGuessCapacityTwoOnePassOnCandidates
  rw [candidateFeedbackScores_length_eq_responseScores h g hvalid]

theorem ab510_validNonWinScores_pairwiseDistinct :
    PairwiseDistinct (validNonWinScores 5 10) := by
  decide

/-- A one-pass finite representative bound transfers to the complete node-7 capacity. -/
theorem compactNode7_contextualCapacity_two_le_of_onePass_rep_bounds
    (sc : Score) {bound : Nat}
    (hreps : ∀ r ∈ compactNode7Reps,
      contextualGuessCapacityTwoOnePassOnCandidates (compactNode7HistoryAt sc)
        (contextualCandidateSet (compactNode7HistoryAt sc)) r ≤ bound) :
    contextualCapacity (compactNode7HistoryAt sc) 2 ≤ bound := by
  apply contextualCapacity_le_of_stabilizerOrbitRepresentatives
    (hdepth := by omega) compactNode7Reps (compactNode7_orbit_coverage_at sc)
  intro r hr
  rw [contextualGuessCapacity_two_eq_onePassCount
    (compactNode7HistoryAt sc) r ab510_validNonWinScores_pairwiseDistinct]
  exact hreps r hr

end ABVerify
