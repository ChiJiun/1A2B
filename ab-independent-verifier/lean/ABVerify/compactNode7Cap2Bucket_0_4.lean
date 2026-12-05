import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_0_4_check :
    compactNode7Cap2RowCheck (0, 4)
      (contextualCandidateSet (compactNode7HistoryAt (0, 4))) 14 = true := by
  decide

theorem compactNode7Cap2Bucket_0_4_value :
    contextualCapacity (compactNode7HistoryAt (0, 4)) 2 = 14 :=
  compactNode7Cap2RowCheck_sound (0, 4) 14 compactNode7Cap2Bucket_0_4_check

end ABVerify
