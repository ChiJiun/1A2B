import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_1_1_check :
    compactNode7Cap2CompatibleRowCheck (1, 1) = true := by
  decide

theorem compactNode7Cap2Bucket_1_1_value :
    contextualCapacity (compactNode7HistoryAt (1, 1)) 2 = 19 :=
  compactNode7Cap2CompatibleRowCheck_sound (1, 1) compactNode7Cap2Bucket_1_1_check

end ABVerify
