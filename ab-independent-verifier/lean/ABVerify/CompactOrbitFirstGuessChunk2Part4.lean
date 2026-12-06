import ABVerify.CompactOrbitFirstGuessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem cap3CanonicalGuessChunk2Part4_check :
    allBool cap3CanonicalGuessPairValid
      (List.take 1000 (List.drop 14000 cap3CanonicalGuessPairs)) = true := by
  decide

end ABVerify
