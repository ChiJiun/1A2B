import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_0_1_check :
    compactNode7Cap2RowCheck (0, 1)
      (contextualCandidateSet (compactNode7HistoryAt (0, 1))) 14 = true := by
  decide

theorem compactNode7Cap2Bucket_0_1_value :
    contextualCapacity (compactNode7HistoryAt (0, 1)) 2 = 14 :=
  compactNode7Cap2RowCheck_sound (0, 1) 14 compactNode7Cap2Bucket_0_1_check

end ABVerify
