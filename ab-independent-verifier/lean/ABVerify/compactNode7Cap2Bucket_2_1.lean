import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_2_1_check :
    compactNode7Cap2RowCheck (2, 1)
      (contextualCandidateSet (compactNode7HistoryAt (2, 1))) 18 = true := by
  decide

theorem compactNode7Cap2Bucket_2_1_value :
    contextualCapacity (compactNode7HistoryAt (2, 1)) 2 = 18 :=
  compactNode7Cap2RowCheck_sound (2, 1) 18 compactNode7Cap2Bucket_2_1_check

end ABVerify
