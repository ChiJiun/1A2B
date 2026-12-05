import ABVerify.compactNode7Cap2Bucket_4_0
import ABVerify.compactNode7Cap2Bucket_3_2
import ABVerify.compactNode7Cap2Bucket_3_1
import ABVerify.compactNode7Cap2Bucket_3_0
import ABVerify.compactNode7Cap2Bucket_2_3
import ABVerify.compactNode7Cap2Bucket_2_2
import ABVerify.compactNode7Cap2Bucket_2_1
import ABVerify.compactNode7Cap2Bucket_2_0
import ABVerify.compactNode7Cap2Bucket_1_4
import ABVerify.compactNode7Cap2Bucket_1_3
import ABVerify.compactNode7Cap2Bucket_1_2
import ABVerify.compactNode7Cap2Bucket_1_1
import ABVerify.compactNode7Cap2Bucket_1_0
import ABVerify.compactNode7Cap2Bucket_0_5
import ABVerify.compactNode7Cap2Bucket_0_4
import ABVerify.compactNode7Cap2Bucket_0_3
import ABVerify.compactNode7Cap2Bucket_0_2
import ABVerify.compactNode7Cap2Bucket_0_1
import ABVerify.compactNode7Cap2Bucket_0_0

namespace ABVerify

/-- Exact AB(5,10) depth-two capacity after each non-winning first feedback,
    in the same descending order as `validNonWinScores`. -/
def ab510ContextualCap2Table : List (Score × Nat) :=
  [ ((4, 0), contextualCapacity (compactNode7HistoryAt (4, 0)) 2),
    ((3, 2), contextualCapacity (compactNode7HistoryAt (3, 2)) 2),
    ((3, 1), contextualCapacity (compactNode7HistoryAt (3, 1)) 2),
    ((3, 0), contextualCapacity (compactNode7HistoryAt (3, 0)) 2),
    ((2, 3), contextualCapacity (compactNode7HistoryAt (2, 3)) 2),
    ((2, 2), contextualCapacity (compactNode7HistoryAt (2, 2)) 2),
    ((2, 1), contextualCapacity (compactNode7HistoryAt (2, 1)) 2),
    ((2, 0), contextualCapacity (compactNode7HistoryAt (2, 0)) 2),
    ((1, 4), contextualCapacity (compactNode7HistoryAt (1, 4)) 2),
    ((1, 3), contextualCapacity (compactNode7HistoryAt (1, 3)) 2),
    ((1, 2), contextualCapacity (compactNode7HistoryAt (1, 2)) 2),
    ((1, 1), contextualCapacity (compactNode7HistoryAt (1, 1)) 2),
    ((1, 0), contextualCapacity (compactNode7HistoryAt (1, 0)) 2),
    ((0, 5), contextualCapacity (compactNode7HistoryAt (0, 5)) 2),
    ((0, 4), contextualCapacity (compactNode7HistoryAt (0, 4)) 2),
    ((0, 3), contextualCapacity (compactNode7HistoryAt (0, 3)) 2),
    ((0, 2), contextualCapacity (compactNode7HistoryAt (0, 2)) 2),
    ((0, 1), contextualCapacity (compactNode7HistoryAt (0, 1)) 2),
    ((0, 0), contextualCapacity (compactNode7HistoryAt (0, 0)) 2) ]

theorem ab510ContextualCap2Table_values :
    ab510ContextualCap2Table =
      [ ((4, 0), 7), ((3, 2), 4), ((3, 1), 11), ((3, 0), 15),
        ((2, 3), 4), ((2, 2), 14), ((2, 1), 18), ((2, 0), 17),
        ((1, 4), 5), ((1, 3), 14), ((1, 2), 19), ((1, 1), 19), ((1, 0), 13),
        ((0, 5), 5), ((0, 4), 14), ((0, 3), 19), ((0, 2), 19), ((0, 1), 14),
        ((0, 0), 5) ] := by
  simp [ab510ContextualCap2Table,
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

theorem ab510ContextualCap2Table_scores :
    ab510ContextualCap2Table.map Prod.fst = validNonWinScores 5 10 := by
  decide

theorem ab510ContextualCap2Table_sum :
    (ab510ContextualCap2Table.map Prod.snd).sum = 236 := by
  rw [ab510ContextualCap2Table_values]
  decide

theorem ab510Cap3RowSum_from_cap2Table :
    1 + (ab510ContextualCap2Table.map Prod.snd).sum = 237 := by
  rw [ab510ContextualCap2Table_sum]

end ABVerify
