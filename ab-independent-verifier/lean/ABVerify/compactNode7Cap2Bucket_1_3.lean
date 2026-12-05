import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_1_3_check :
    compactNode7Cap2RowCheck (1, 3)
      (contextualCandidateSet (compactNode7HistoryAt (1, 3))) 14 = true := by
  decide

theorem compactNode7Cap2Bucket_1_3_value :
    contextualCapacity (compactNode7HistoryAt (1, 3)) 2 = 14 :=
  compactNode7Cap2RowCheck_sound (1, 3) 14 compactNode7Cap2Bucket_1_3_check

end ABVerify
