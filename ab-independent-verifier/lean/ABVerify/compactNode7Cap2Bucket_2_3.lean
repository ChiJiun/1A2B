import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_2_3_check :
    compactNode7Cap2RowCheck (2, 3)
      (contextualCandidateSet (compactNode7HistoryAt (2, 3))) 4 = true := by
  decide

theorem compactNode7Cap2Bucket_2_3_value :
    contextualCapacity (compactNode7HistoryAt (2, 3)) 2 = 4 :=
  compactNode7Cap2RowCheck_sound (2, 3) 4 compactNode7Cap2Bucket_2_3_check

end ABVerify
