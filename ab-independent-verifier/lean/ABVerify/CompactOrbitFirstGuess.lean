import ABVerify.CompactOrbitFirstGuessChunk0
import ABVerify.CompactOrbitFirstGuessChunk1
import ABVerify.CompactOrbitFirstGuessChunk2
import ABVerify.CompactOrbitFirstGuessChunk3
import ABVerify.CompactOrbitFirstGuessChunk4
import ABVerify.CompactOrbitFirstGuessChunk5
import ABVerify.CompactOrbitFirstGuessChunk6

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem cap3CanonicalFirstGuess_orbit_coverage :
    checkOrbitCoverageTable ([] : History 5 10) [cap3CanonicalRoot]
      cap3CanonicalGuessWitnesses = true := by
  have hlen : cap3CanonicalGuessWitnesses.length = (allCodes 5 10).length := by
    simp [cap3CanonicalGuessWitnesses]
  have hpairs :
      allBool cap3CanonicalGuessPairValid cap3CanonicalGuessPairs = true := by
    rw [← List.take_append_drop 5000 cap3CanonicalGuessPairs, allBool_append]
    rw [cap3CanonicalGuessChunk0_check]
    simp only [Bool.true_and]
    rw [← List.take_append_drop 5000 (List.drop 5000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 5000 (List.drop 10000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 5000 (List.drop 15000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 5000 (List.drop 20000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 5000 (List.drop 25000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk5_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    exact cap3CanonicalGuessChunk6_check
  unfold checkOrbitCoverageTable
  change (decide (cap3CanonicalGuessWitnesses.length = (allCodes 5 10).length) &&
    allBool cap3CanonicalGuessPairValid cap3CanonicalGuessPairs) = true
  simp only [Bool.and_eq_true]
  exact ⟨by simp [hlen], hpairs⟩

end ABVerify
