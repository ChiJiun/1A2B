import ABVerify.CompactOrbitFirstGuessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem cap3CanonicalGuessChunk6_check :
    allBool cap3CanonicalGuessPairValid
      (List.drop 30000 cap3CanonicalGuessPairs) = true := by
  decide

end ABVerify
