import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_2_2_check :
    compactNode7Cap2RowCheck (2, 2)
      (contextualCandidateSet (compactNode7HistoryAt (2, 2))) 14 = true := by
  decide

theorem compactNode7Cap2Bucket_2_2_value :
    contextualCapacity (compactNode7HistoryAt (2, 2)) 2 = 14 :=
  compactNode7Cap2RowCheck_sound (2, 2) 14 compactNode7Cap2Bucket_2_2_check

end ABVerify
