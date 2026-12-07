import ABVerify.CompactOrbitCap2TableBase
import ABVerify.CompactOrbitCap2Bucket01Base
import ABVerify.CompactOrbitCap2Bucket01Chunk00
import ABVerify.CompactOrbitCap2Bucket01Chunk01
import ABVerify.CompactOrbitCap2Bucket01Chunk02
import ABVerify.CompactOrbitCap2Bucket01Chunk03
import ABVerify.CompactOrbitCap2Bucket01Chunk04
import ABVerify.CompactOrbitCap2Bucket01Chunk05
import ABVerify.CompactOrbitCap2Bucket01Chunk06
import ABVerify.CompactOrbitCap2Bucket01Chunk07
import ABVerify.CompactOrbitCap2Bucket01Chunk08
import ABVerify.CompactOrbitCap2Bucket01Witness

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

private theorem anyBool_append_bucket01 {α : Type} (pred : α → Bool)
    (xs ys : List α) :
    anyBool pred (xs ++ ys) = (anyBool pred xs || anyBool pred ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [anyBool, ih, Bool.or_assoc]

theorem compactNode7Cap2Bucket_0_1_check :
    compactNode7Cap2RowCheck (0, 1)
      (contextualCandidateSet (compactNode7HistoryAt (0, 1))) 14 = true := by
  rw [compactNode7Cap2RowCheck_spec]
  have hupper : allBool compactNode7Cap2Bucket01UpperPred compactNode7Reps = true := by
    rw [← List.take_append_drop 4 compactNode7Reps, allBool_append]
    rw [compactNode7Cap2Bucket01Chunk00_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 4 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk01_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 8 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk02_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 12 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk03_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 16 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk04_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 20 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk05_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 24 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk06_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 4 (List.drop 28 compactNode7Reps), allBool_append]
    rw [compactNode7Cap2Bucket01Chunk07_upper]
    simp only [Bool.true_and, List.drop_drop, Nat.reduceAdd]
    exact compactNode7Cap2Bucket01Chunk08_upper
  have hwitnessSuffix : anyBool compactNode7Cap2Bucket01WitnessPred
      (compactNode7Reps.drop 32) = true := compactNode7Cap2Bucket01Witness
  have hwitness : anyBool compactNode7Cap2Bucket01WitnessPred compactNode7Reps = true := by
    rw [← List.take_append_drop 32 compactNode7Reps, anyBool_append_bucket01]
    rw [hwitnessSuffix]
    simp
  rw [Bool.and_eq_true]
  change allBool
    (fun r : Code 5 10 => decide
      (contextualGuessCapacityTwoOnePassOnCandidates
        (compactNode7HistoryAt (0, 1))
        (contextualCandidateSet (compactNode7HistoryAt (0, 1))) r ≤ 14))
    compactNode7Reps = true at hupper
  change anyBool
    (fun r : Code 5 10 => decide
      (contextualGuessCapacityTwoOnePassOnCandidates
        (compactNode7HistoryAt (0, 1))
        (contextualCandidateSet (compactNode7HistoryAt (0, 1))) r = 14))
    compactNode7Reps = true at hwitness
  exact ⟨hupper, hwitness⟩

theorem compactNode7Cap2Bucket_0_1_value :
    contextualCapacity (compactNode7HistoryAt (0, 1)) 2 = 14 :=
  compactNode7Cap2RowCheck_sound (0, 1) 14 compactNode7Cap2Bucket_0_1_check

end ABVerify
