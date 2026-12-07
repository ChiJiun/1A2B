import ABVerify.CompactOrbitCap2Bucket01Base

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem compactNode7Cap2Bucket01Chunk05_upper :
    allBool compactNode7Cap2Bucket01UpperPred ((compactNode7Reps.drop 20).take 4) = true := by
  unfold compactNode7Cap2Bucket01UpperPred
  decide

end ABVerify
