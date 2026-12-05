import ABVerify.CompactOrbitCap2TableBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ABVerify

theorem compactNode7Cap2Bucket_0_5_check :
    compactNode7Cap2RowCheck (0, 5)
      (contextualCandidateSet (compactNode7HistoryAt (0, 5))) 5 = true := by
  decide

theorem compactNode7Cap2Bucket_0_5_value :
    contextualCapacity (compactNode7HistoryAt (0, 5)) 2 = 5 :=
  compactNode7Cap2RowCheck_sound (0, 5) 5 compactNode7Cap2Bucket_0_5_check

end ABVerify
