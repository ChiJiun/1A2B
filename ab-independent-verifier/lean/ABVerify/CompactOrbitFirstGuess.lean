import ABVerify.CompactOrbitFirstGuessChunk0
import ABVerify.CompactOrbitFirstGuessChunk0Part1
import ABVerify.CompactOrbitFirstGuessChunk0Part2
import ABVerify.CompactOrbitFirstGuessChunk0Part3
import ABVerify.CompactOrbitFirstGuessChunk0Part4
import ABVerify.CompactOrbitFirstGuessChunk1
import ABVerify.CompactOrbitFirstGuessChunk1Part1
import ABVerify.CompactOrbitFirstGuessChunk1Part2
import ABVerify.CompactOrbitFirstGuessChunk1Part3
import ABVerify.CompactOrbitFirstGuessChunk1Part4
import ABVerify.CompactOrbitFirstGuessChunk2
import ABVerify.CompactOrbitFirstGuessChunk2Part1
import ABVerify.CompactOrbitFirstGuessChunk2Part2
import ABVerify.CompactOrbitFirstGuessChunk2Part3
import ABVerify.CompactOrbitFirstGuessChunk2Part4
import ABVerify.CompactOrbitFirstGuessChunk3
import ABVerify.CompactOrbitFirstGuessChunk3Part1
import ABVerify.CompactOrbitFirstGuessChunk3Part2
import ABVerify.CompactOrbitFirstGuessChunk3Part3
import ABVerify.CompactOrbitFirstGuessChunk3Part4
import ABVerify.CompactOrbitFirstGuessChunk4
import ABVerify.CompactOrbitFirstGuessChunk4Part1
import ABVerify.CompactOrbitFirstGuessChunk4Part2
import ABVerify.CompactOrbitFirstGuessChunk4Part3
import ABVerify.CompactOrbitFirstGuessChunk4Part4
import ABVerify.CompactOrbitFirstGuessChunk5
import ABVerify.CompactOrbitFirstGuessChunk5Part1
import ABVerify.CompactOrbitFirstGuessChunk5Part2
import ABVerify.CompactOrbitFirstGuessChunk5Part3
import ABVerify.CompactOrbitFirstGuessChunk5Part4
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
    rw [← List.take_append_drop 1000 cap3CanonicalGuessPairs, allBool_append]
    rw [cap3CanonicalGuessChunk0_check]
    simp only [Bool.true_and]
    rw [← List.take_append_drop 1000 (List.drop 1000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk0Part1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 2000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk0Part2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 3000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk0Part3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 4000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk0Part4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 5000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 6000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk1Part1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 7000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk1Part2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 8000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk1Part3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 9000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk1Part4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 10000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 11000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk2Part1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 12000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk2Part2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 13000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk2Part3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 14000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk2Part4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 15000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 16000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk3Part1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 17000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk3Part2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 18000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk3Part3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 19000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk3Part4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 20000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 21000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk4Part1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 22000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk4Part2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 23000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk4Part3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 24000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk4Part4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 25000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk5_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 26000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk5Part1_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 27000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk5Part2_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 28000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk5Part3_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [← List.take_append_drop 1000 (List.drop 29000 cap3CanonicalGuessPairs), allBool_append]
    rw [cap3CanonicalGuessChunk5Part4_check]
    simp only [Bool.true_and]
    simp only [List.drop_drop, Nat.reduceAdd]
    exact cap3CanonicalGuessChunk6_check
  unfold checkOrbitCoverageTable
  change (decide (cap3CanonicalGuessWitnesses.length = (allCodes 5 10).length) &&
    allBool cap3CanonicalGuessPairValid cap3CanonicalGuessPairs) = true
  simp only [Bool.and_eq_true]
  exact ⟨by simp [hlen], hpairs⟩

end ABVerify
