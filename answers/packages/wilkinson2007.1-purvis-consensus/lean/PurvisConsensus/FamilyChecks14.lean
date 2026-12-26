import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked2688 :
    (((familyTable 63).drop 2688).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2704 :
    (((familyTable 63).drop 2704).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2720 :
    (((familyTable 63).drop 2720).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2736 :
    (((familyTable 63).drop 2736).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
