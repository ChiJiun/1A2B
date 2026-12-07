import ABVerify.CompactOrbitCap2TableBase

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

def compactNode7Cap2Bucket01UpperPred (r : Code 5 10) : Bool :=
  decide (contextualGuessCapacityTwoOnePassOnCandidates
    (compactNode7HistoryAt (0, 1))
    (contextualCandidateSet (compactNode7HistoryAt (0, 1))) r ≤ 14)

def compactNode7Cap2Bucket01WitnessPred (r : Code 5 10) : Bool :=
  decide (contextualGuessCapacityTwoOnePassOnCandidates
    (compactNode7HistoryAt (0, 1))
    (contextualCandidateSet (compactNode7HistoryAt (0, 1))) r = 14)

end ABVerify
