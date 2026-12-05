import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_4_0_check :
    compactNode7Cap2RowCheck (4, 0)
      (contextualCandidateSet (compactNode7HistoryAt (4, 0))) 7 = true := by
  decide

theorem compactNode7Cap2Bucket_4_0_value :
    contextualCapacity (compactNode7HistoryAt (4, 0)) 2 = 7 :=
  compactNode7Cap2RowCheck_sound (4, 0) 7 compactNode7Cap2Bucket_4_0_check

end ABVerify
