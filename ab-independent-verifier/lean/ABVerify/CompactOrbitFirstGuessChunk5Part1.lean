import ABVerify.CompactOrbitFirstGuessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem cap3CanonicalGuessChunk5Part1_check :
    allBool cap3CanonicalGuessPairValid
      (List.take 1000 (List.drop 26000 cap3CanonicalGuessPairs)) = true := by
  decide

end ABVerify
