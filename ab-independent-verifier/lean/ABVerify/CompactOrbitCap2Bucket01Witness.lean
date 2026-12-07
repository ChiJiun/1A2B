import ABVerify.CompactOrbitCap2Bucket01Base

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem compactNode7Cap2Bucket01Witness :
    anyBool compactNode7Cap2Bucket01WitnessPred
      (compactNode7Reps.drop 32) = true := by
  unfold compactNode7Cap2Bucket01WitnessPred
  decide

end ABVerify
