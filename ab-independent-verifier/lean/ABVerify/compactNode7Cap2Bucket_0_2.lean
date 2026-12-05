import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_0_2_check :
    compactNode7Cap2CompatibleRowCheck (0, 2) = true := by
  decide

theorem compactNode7Cap2Bucket_0_2_value :
    contextualCapacity (compactNode7HistoryAt (0, 2)) 2 = 19 :=
  compactNode7Cap2CompatibleRowCheck_sound (0, 2) compactNode7Cap2Bucket_0_2_check

end ABVerify
