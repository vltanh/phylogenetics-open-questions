import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked0384 :
    (((familyTable 63).drop 384).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0400 :
    (((familyTable 63).drop 400).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0416 :
    (((familyTable 63).drop 416).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0432 :
    (((familyTable 63).drop 432).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0448 :
    (((familyTable 63).drop 448).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0464 :
    (((familyTable 63).drop 464).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0480 :
    (((familyTable 63).drop 480).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0496 :
    (((familyTable 63).drop 496).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0512 :
    (((familyTable 63).drop 512).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0528 :
    (((familyTable 63).drop 528).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0544 :
    (((familyTable 63).drop 544).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0560 :
    (((familyTable 63).drop 560).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
