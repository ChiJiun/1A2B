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

end ABVerify
