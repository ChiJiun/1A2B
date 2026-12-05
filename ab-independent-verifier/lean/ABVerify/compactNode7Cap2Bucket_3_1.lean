import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_3_1_check :
    compactNode7Cap2RowCheck (3, 1)
      (contextualCandidateSet (compactNode7HistoryAt (3, 1))) 11 = true := by
  decide

theorem compactNode7Cap2Bucket_3_1_value :
    contextualCapacity (compactNode7HistoryAt (3, 1)) 2 = 11 :=
  compactNode7Cap2RowCheck_sound (3, 1) 11 compactNode7Cap2Bucket_3_1_check

end ABVerify
