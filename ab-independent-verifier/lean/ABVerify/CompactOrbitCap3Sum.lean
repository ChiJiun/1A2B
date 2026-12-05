import ABVerify.CompactOrbitCap2Table
import ABVerify.CompactOrbitFirstGuessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem cap3CanonicalRoot_parse :
    parseCode 5 10 [0, 1, 2, 3, 4] = some cap3CanonicalRoot := by
  decide

theorem compactNode7HistoryAt_eq_cap3CanonicalRoot (sc : Score) :
    compactNode7HistoryAt sc = [(cap3CanonicalRoot, sc)] := by
  simp [compactNode7HistoryAt, cap3CanonicalRoot_parse]

theorem cap3_sumMap_eq_list_sum {α : Type} (f : α → Nat) (xs : List α) :
    sumMap f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumMap, ih]

/-- Exact sum of the 19 verified CAP2 buckets after the canonical first guess. -/
theorem ab510CanonicalFirstGuess_bucketSum :
    sumMap (fun sc => contextualCapacity [(cap3CanonicalRoot, sc)] 2)
      (validNonWinScores 5 10) = 236 := by
  have hrowMap :
      (validNonWinScores 5 10).map
        (fun sc => contextualCapacity (compactNode7HistoryAt sc) 2) =
      ab510ContextualCap2Table.map Prod.snd := by
    rw [← ab510ContextualCap2Table_scores, ab510ContextualCap2Table_values]
    simp only [List.map_cons, List.map_nil,
      compactNode7Cap2Bucket_4_0_value, compactNode7Cap2Bucket_3_2_value,
      compactNode7Cap2Bucket_3_1_value, compactNode7Cap2Bucket_3_0_value,
      compactNode7Cap2Bucket_2_3_value, compactNode7Cap2Bucket_2_2_value,
      compactNode7Cap2Bucket_2_1_value, compactNode7Cap2Bucket_2_0_value,
      compactNode7Cap2Bucket_1_4_value, compactNode7Cap2Bucket_1_3_value,
      compactNode7Cap2Bucket_1_2_value, compactNode7Cap2Bucket_1_1_value,
      compactNode7Cap2Bucket_1_0_value, compactNode7Cap2Bucket_0_5_value,
      compactNode7Cap2Bucket_0_4_value, compactNode7Cap2Bucket_0_3_value,
      compactNode7Cap2Bucket_0_2_value, compactNode7Cap2Bucket_0_1_value,
      compactNode7Cap2Bucket_0_0_value]
  have hrowSum :
      sumMap (fun sc => contextualCapacity (compactNode7HistoryAt sc) 2)
        (validNonWinScores 5 10) = 236 := by
    rw [cap3_sumMap_eq_list_sum, hrowMap]
    exact ab510ContextualCap2Table_sum
  have heq := sumMap_congr_of_forall_mem
    (fun sc => contextualCapacity [(cap3CanonicalRoot, sc)] 2)
    (fun sc => contextualCapacity (compactNode7HistoryAt sc) 2)
    (validNonWinScores 5 10)
    (by
      intro sc _
      rw [← compactNode7HistoryAt_eq_cap3CanonicalRoot sc])
  exact heq.trans hrowSum

end ABVerify
