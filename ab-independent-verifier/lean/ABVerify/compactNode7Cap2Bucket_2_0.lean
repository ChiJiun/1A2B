import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_2_0_check :
    compactNode7Cap2RowCheck (2, 0)
      (contextualCandidateSet (compactNode7HistoryAt (2, 0))) 17 = true := by
  decide

theorem compactNode7Cap2Bucket_2_0_value :
    contextualCapacity (compactNode7HistoryAt (2, 0)) 2 = 17 :=
  compactNode7Cap2RowCheck_sound (2, 0) 17 compactNode7Cap2Bucket_2_0_check

end ABVerify
