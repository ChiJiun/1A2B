import ABVerify.AB510Cap3Branch

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

/-- A valid fallback used only when a witness integer fails to parse. The checker also
requires the decoded code's decimal identifier to equal the input, so an invalid integer
cannot silently become a witness for a different code. -/
def ab510WitnessDefaultCode : Code 5 10 :=
  ⟨[0, 1, 2, 3, 4], by decide, by decide⟩

/-- Fixed-width decimal identifier for a five-symbol code. -/
def ab510WitnessCodeId (s : Code 5 10) : Nat :=
  s.syms.foldl (fun acc d => acc * 10 + d.val) 0

/-- Decode the five decimal digits of an identifier into a legal code when possible. -/
def ab510WitnessDigits (n : Nat) : List Nat :=
  [n / 10000 % 10, n / 1000 % 10, n / 100 % 10, n / 10 % 10, n % 10]

def ab510WitnessDecode (n : Nat) : Code 5 10 :=
  match parseCode 5 10 (ab510WitnessDigits n) with
  | some s => s
  | none => ab510WitnessDefaultCode

/-- A cheap executable check for strict increase. The corresponding proposition below
requires every earlier identifier to be smaller than every later one. -/
def ab510StrictIncreasingB : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x < y) && ab510StrictIncreasingB (y :: xs)

def ab510StrictIncreasing : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ ab510StrictIncreasing xs

theorem ab510StrictIncreasingB_sound (xs : List Nat)
    (h : ab510StrictIncreasingB xs = true) : ab510StrictIncreasing xs := by
  induction xs with
  | nil => simp [ab510StrictIncreasing]
  | cons x xs ih =>
    cases xs with
    | nil => simp [ab510StrictIncreasingB, ab510StrictIncreasing]
    | cons y ys =>
      simp only [ab510StrictIncreasingB, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hxy, htail⟩
      have htailProp := ih htail
      constructor
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hxy
        · exact Nat.lt_trans hxy (htailProp.1 z hz)
      · exact htailProp

theorem ab510StrictIncreasing_pairwiseDistinct (xs : List Nat)
    (h : ab510StrictIncreasing xs) : PairwiseDistinct xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rcases h with ⟨hhead, htail⟩
    apply PairwiseDistinct.cons
    · intro y hy hxy
      subst y
      exact Nat.lt_irrefl x (hhead x hy)
    · exact ih htail

theorem ab510StrictIncreasingB_pairwiseDistinct (xs : List Nat)
    (h : ab510StrictIncreasingB xs = true) : PairwiseDistinct xs :=
  ab510StrictIncreasing_pairwiseDistinct xs (ab510StrictIncreasingB_sound xs h)

theorem ab510PairwiseDistinct_map_of_injectiveOn {α β : Type} {xs : List α}
    (f : α → β) (hpd : PairwiseDistinct xs)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    PairwiseDistinct (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases hpd with
    | cons hhead htail =>
      apply PairwiseDistinct.cons
      · intro y hy hEq
        rcases List.mem_map.mp hy with ⟨b, hb, hby⟩
        have hab : a = b := hinj a (by simp) b (by simp [hb]) (by
          rw [hby]
          exact hEq)
        exact hhead b hb hab
      · apply ih htail
        intro a' ha' b hb' heq
        exact hinj a' (by simp [ha']) b (by simp [hb']) heq

/-- Check 238 or more code identifiers in increasing order, with each decoded secret
compatible with the history and sharing the stated response to `g`. -/
def checkAb510Cap3WitnessRow (h : History 5 10) (g : Code 5 10)
    (sc : Score) (ids : List Nat) : Bool :=
  decide (237 < ids.length) &&
    (decide (sc ≠ (5, 0)) &&
      (ab510StrictIncreasingB ids &&
        allBool (fun n =>
          let s := ab510WitnessDecode n
          decide (ab510WitnessCodeId s = n) &&
            (historyCompatibleB h s && decide (feedback g s = sc))) ids))

theorem checkAb510Cap3WitnessRow_sound {h : History 5 10} {g : Code 5 10}
    {sc : Score} {ids : List Nat}
    (hok : checkAb510Cap3WitnessRow h g sc ids = true) :
    ¬ SolvableSet (filterBucket (contextualCandidateSet h) g sc) 3 := by
  unfold checkAb510Cap3WitnessRow at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hlen, ⟨hsc, ⟨hinc, hall⟩⟩⟩
  have hcodeEnc : ∀ n ∈ ids, ab510WitnessCodeId (ab510WitnessDecode n) = n := by
    intro n hn
    have hitem := (allBool_eq_true_iff.mp hall) n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    exact hitem.1
  have hidsPd := ab510StrictIncreasingB_pairwiseDistinct ids hinc
  have hdecodeInj : ∀ n ∈ ids, ∀ m ∈ ids,
      ab510WitnessDecode n = ab510WitnessDecode m → n = m := by
    intro n hn m hm hEq
    have h1 := hcodeEnc n hn
    have h2 := hcodeEnc m hm
    calc
      n = ab510WitnessCodeId (ab510WitnessDecode n) := h1.symm
      _ = ab510WitnessCodeId (ab510WitnessDecode m) := congrArg ab510WitnessCodeId hEq
      _ = m := h2
  have hcodesPd : PairwiseDistinct (ids.map ab510WitnessDecode) :=
    ab510PairwiseDistinct_map_of_injectiveOn ab510WitnessDecode hidsPd hdecodeInj
  have hmem : ∀ s ∈ ids.map ab510WitnessDecode,
      s ∈ filterBucket (contextualCandidateSet h) g sc := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
    have hitem := (allBool_eq_true_iff.mp hall) n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨_, ⟨hcompatB, hfb⟩⟩
    have hcompat := historyCompatibleB_eq_true_iff.mp hcompatB
    have hcontext : ab510WitnessDecode n ∈ contextualCandidateSet (h ++ [(g, sc)]) := by
      apply mem_contextualCandidateSet_iff.mpr
      rw [compatibleWithHistory_append_single]
      exact ⟨hcompat, hfb⟩
    exact (mem_contextualCandidateSet_append_iff_filterBucket hsc).mp hcontext
  intro hsol
  rcases hsol with ⟨σ, hσ⟩
  have hsolWitnesses : SolvableSet (ids.map ab510WitnessDecode) 3 := by
    refine ⟨σ, ?_⟩
    intro s hs
    exact hσ s (hmem s hs)
  have hcap := ab510SolvableSet_three_length_le_237 hcodesPd hsolWitnesses
  have hlenMap : (ids.map ab510WitnessDecode).length = ids.length := by simp
  rw [hlenMap] at hcap
  omega

def checkAb510Cap3WitnessRows (h : History 5 10)
    (rows : List (Code 5 10 × Score)) (idsRows : List (List Nat)) : Bool :=
  decide (rows.length = idsRows.length) &&
    allBool (fun pair : (Code 5 10 × Score) × List Nat =>
      checkAb510Cap3WitnessRow h pair.1.1 pair.1.2 pair.2) (rows.zip idsRows)

theorem checkAb510Cap3WitnessRows_append_of_true {h : History 5 10}
    {rows1 rows2 : List (Code 5 10 × Score)}
    {ids1 ids2 : List (List Nat)}
    (hleft : checkAb510Cap3WitnessRows h rows1 ids1 = true)
    (hright : checkAb510Cap3WitnessRows h rows2 ids2 = true) :
    checkAb510Cap3WitnessRows h (rows1 ++ rows2) (ids1 ++ ids2) = true := by
  have hlen1 : rows1.length = ids1.length := by
    unfold checkAb510Cap3WitnessRows at hleft
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
    exact hleft.1
  have hlen2 : rows2.length = ids2.length := by
    unfold checkAb510Cap3WitnessRows at hright
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
    exact hright.1
  have hall1 : allBool (fun pair : (Code 5 10 × Score) × List Nat =>
      checkAb510Cap3WitnessRow h pair.1.1 pair.1.2 pair.2) (rows1.zip ids1) = true := by
    unfold checkAb510Cap3WitnessRows at hleft
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
    exact hleft.2
  have hall2 : allBool (fun pair : (Code 5 10 × Score) × List Nat =>
      checkAb510Cap3WitnessRow h pair.1.1 pair.1.2 pair.2) (rows2.zip ids2) = true := by
    unfold checkAb510Cap3WitnessRows at hright
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
    exact hright.2
  unfold checkAb510Cap3WitnessRows
  rw [List.zip_append hlen1, allBool_append]
  simp [List.length_append, hlen1, hlen2, hall1, hall2]

theorem checkAb510Cap3WitnessRows_sound {h : History 5 10}
    {rows : List (Code 5 10 × Score)} {idsRows : List (List Nat)}
    (hok : checkAb510Cap3WitnessRows h rows idsRows = true) :
    ∀ row ∈ rows, ¬ SolvableSet (filterBucket (contextualCandidateSet h) row.1 row.2) 3 := by
  unfold checkAb510Cap3WitnessRows at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hlen, hall⟩
  have hchecks := allBool_eq_true_iff.mp hall
  intro row hrow
  obtain ⟨ids, hzip⟩ := exists_mem_zip_of_mem hlen hrow
  exact checkAb510Cap3WitnessRow_sound (hchecks (row, ids) hzip)

/-- A compact depth-four branch certificate: each representative has 238 explicit secret
witnesses in one response bucket, while `coverage` proves that the representatives cover
all legal guesses under history-fixing symmetries. -/
def checkAb510Cap3BranchWithWitnesses (h : History 5 10)
    (rows : List (Code 5 10 × Score))
    (coverage : List (Code 5 10 × SymOrbitWitness 5 10))
    (idsRows : List (List Nat)) : Bool :=
  decide (coverage.map Prod.fst = allCodes 5 10) &&
    (checkSymOrbitPairs h (rows.map Prod.fst) coverage &&
      checkAb510Cap3WitnessRows h rows idsRows)

theorem checkAb510Cap3BranchWithWitnesses_sound {h : History 5 10}
    {rows : List (Code 5 10 × Score)}
    {coverage : List (Code 5 10 × SymOrbitWitness 5 10)}
    {idsRows : List (List Nat)}
    (hok : checkAb510Cap3BranchWithWitnesses h rows coverage idsRows = true) :
    ¬ SolvableSet (contextualCandidateSet h) 4 := by
  unfold checkAb510Cap3BranchWithWitnesses at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hcodes, ⟨horbits, hrows⟩⟩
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
    obtain ⟨r, hr, γ, hfixed, hmap⟩ := checkSymOrbitPairs_sound horbits (g, w) hpair
    rcases List.mem_map.mp hr with ⟨row, hrow, hrowfst⟩
    cases row with
    | mk r' sc =>
      change r' = r at hrowfst
      subst r'
      have hunsolRep := checkAb510Cap3WitnessRows_sound hrows (r, sc) hrow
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

#print axioms checkAb510Cap3WitnessRow_sound
#print axioms checkAb510Cap3BranchWithWitnesses_sound

end ABVerify
