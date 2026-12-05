import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_3_2_check :
    compactNode7Cap2RowCheck (3, 2)
      (contextualCandidateSet (compactNode7HistoryAt (3, 2))) 4 = true := by
  decide

theorem compactNode7Cap2Bucket_3_2_value :
    contextualCapacity (compactNode7HistoryAt (3, 2)) 2 = 4 :=
  compactNode7Cap2RowCheck_sound (3, 2) 4 compactNode7Cap2Bucket_3_2_check

end ABVerify
