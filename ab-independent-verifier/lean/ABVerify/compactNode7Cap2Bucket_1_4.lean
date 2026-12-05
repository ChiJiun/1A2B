import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_1_4_check :
    compactNode7Cap2RowCheck (1, 4)
      (contextualCandidateSet (compactNode7HistoryAt (1, 4))) 5 = true := by
  decide

theorem compactNode7Cap2Bucket_1_4_value :
    contextualCapacity (compactNode7HistoryAt (1, 4)) 2 = 5 :=
  compactNode7Cap2RowCheck_sound (1, 4) 5 compactNode7Cap2Bucket_1_4_check

end ABVerify
