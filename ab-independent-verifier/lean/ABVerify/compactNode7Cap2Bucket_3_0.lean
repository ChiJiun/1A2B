import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_3_0_check :
    compactNode7Cap2RowCheck (3, 0)
      (contextualCandidateSet (compactNode7HistoryAt (3, 0))) 15 = true := by
  decide

theorem compactNode7Cap2Bucket_3_0_value :
    contextualCapacity (compactNode7HistoryAt (3, 0)) 2 = 15 :=
  compactNode7Cap2RowCheck_sound (3, 0) 15 compactNode7Cap2Bucket_3_0_check

end ABVerify
