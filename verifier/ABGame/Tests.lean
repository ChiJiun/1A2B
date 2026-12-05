import ABGame.TreeFile
import ABGame.Capacity

namespace ABGame.Tests

private def oneGuess : String := "0 1 1 0"

/-- The only code still takes one guess. This example uses kernel evaluation. -/
theorem ab11 : AB 1 1 = 1 := by
  apply ab_eq_of_bounds (by decide)
  · exact fileUpperCheck_sound (firstCode (by decide)) oneGuess (by decide)
  · intro strategy
    exact ⟨firstCode (by decide), by simp [solvesWithin, solvesFrom]⟩

example : fileUpperCheck 1 2 1 oneGuess = false := by decide

example : fileUpperCheck 1 1 0 oneGuess = false := by decide

example : checkedCode 2 3 [0, 0] = none := by decide

example : (do
    let g ← checkedCode 3 4 [0, 1, 2]
    let s ← checkedCode 3 4 [0, 2, 3]
    pure (feedback g s)) = some (1, 1) := by decide

example : (allCodes 2 3).length = 6 := by decide

/-- In AB(1,2) either first guess leaves a secret after a 0A0B reply. -/
theorem lower12 : Lower 1 2 1 :=
  fileLowerCheck_sound "0 1 0A0B 1\n0 2 0A0B 1" (by decide)

example : fileLowerCheck 1 2 1 "0 1 0A0B 1" = false := by decide

theorem ab12 : AB 1 2 = 2 :=
  ab_eq_of_bounds (by decide) (upper_exists (by decide) : Upper 1 2 2) lower12

example : (fastAllCodes 2 3).length = 6 := by decide

example : checkK4Refutation (p := 2) (c := 3) (by decide) (0, 2) "" = false := by decide

example : checkK4Refutation (p := 5) (c := 5) (by decide) (1, 4) "" = false := by native_decide

example : checkK4Refutation (p := 5) (c := 5) (by decide) (3, 2)
    (include_str "../../ab5/out/refutation_5_5_1A4B_k4.cert") = false := by native_decide

example : checkK5Refutation (p := 2) (c := 3) (by decide) (0, 2) "" = false := by decide

example : checkK5Refutation (p := 5) (c := 5) (by decide) (1, 4) "" = false := by native_decide

/-- Positive end-to-end `k = 5` (`M(4)`) refutation test on `AB(1, 7)`:
empty certificate refutes via global `M(4) = 4 < 5`. -/
theorem lower17_cap4 : Lower 1 7 6 :=
  checkK5Refutation_sound (p := 1) (c := 7) (by decide) (0, 0) "" (by native_decide)

/-- Positive end-to-end `k = 5` refutation test exercising `N` and `S` (`cap3`) witnesses. -/
example : checkK5Refutation (p := 1) (c := 7) (by decide) (0, 0)
    "G2 2 BUCKET 0A0B\n  1 0A0B N\n  2 0A0B N\n  3 0A0B S\nEND 2 0A0B REFUTED" = true := by
  native_decide

/-- Positive end-to-end `k = 5` refutation test exercising `D` (`checkRefutableThreeM`) witnesses. -/
example : checkK5Refutation (p := 1) (c := 7) (by decide) (0, 0)
    "G2 2 BUCKET 0A0B\n  1 0A0B N\n  2 0A0B N\n  3 0A0B D\nEND 2 0A0B REFUTED" = true := by
  native_decide

theorem ab17 : AB 1 7 = 7 :=
  ab_eq_of_bounds (by decide) (upper_exists (by decide) : Upper 1 7 7) lower17_cap4

#print axioms fileUpperCheckFast_sound
#print axioms refutable_three_of_gt_cap3WithReps
#print axioms refutable_four_of_gt_cap4WithReps
#print axioms checkRefutableTwoM_sound
#print axioms checkRefutableThreeM_sound
#print axioms checkK4Refutation_sound
#print axioms checkK5Refutation_sound
#print axioms ab17

end ABGame.Tests
