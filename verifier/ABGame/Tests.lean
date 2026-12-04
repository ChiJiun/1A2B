import ABGame.TreeFile

namespace ABGame.Tests

private def oneGuess : String := "0 1 1 0"

/-- The only code still takes one guess. The parsed certificate is evaluated natively. -/
theorem ab11 : AB 1 1 = 1 := by
  apply ab_eq_of_bounds (by decide)
  · exact fileUpperCheck_sound (firstCode (by decide)) oneGuess (by native_decide)
  · intro strategy
    exact ⟨firstCode (by decide), by simp [solvesWithin, solvesFrom]⟩

example : fileUpperCheck 1 2 1 oneGuess = false := by native_decide

example : fileUpperCheck 1 1 0 oneGuess = false := by native_decide

example : checkedCode 2 3 [0, 0] = none := by decide

example : (do
    let g ← checkedCode 3 4 [0, 1, 2]
    let s ← checkedCode 3 4 [0, 2, 3]
    pure (feedback g s)) = some (1, 1) := by decide

example : (allCodes 2 3).length = 6 := by decide

/-- In AB(1,2) either first guess leaves a secret after a 0A0B reply. -/
theorem lower12 : Lower 1 2 1 :=
  fileLowerCheck_sound "0 1 0A0B 1\n0 2 0A0B 1" (by native_decide)

example : fileLowerCheck 1 2 1 "0 1 0A0B 1" = false := by native_decide

theorem ab12 : AB 1 2 = 2 :=
  ab_eq_of_bounds (by decide) (upper_exists (by decide) : Upper 1 2 2) lower12

end ABGame.Tests
