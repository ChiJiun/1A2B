import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_1_0_check :
    compactNode7Cap2RowCheck (1, 0)
      (contextualCandidateSet (compactNode7HistoryAt (1, 0))) 13 = true := by
  decide

theorem compactNode7Cap2Bucket_1_0_value :
    contextualCapacity (compactNode7HistoryAt (1, 0)) 2 = 13 :=
  compactNode7Cap2RowCheck_sound (1, 0) 13 compactNode7Cap2Bucket_1_0_check

end ABVerify
