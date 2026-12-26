import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked2304 :
    (((familyTable 63).drop 2304).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2320 :
    (((familyTable 63).drop 2320).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2336 :
    (((familyTable 63).drop 2336).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2352 :
    (((familyTable 63).drop 2352).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2368 :
    (((familyTable 63).drop 2368).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2384 :
    (((familyTable 63).drop 2384).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2400 :
    (((familyTable 63).drop 2400).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2416 :
    (((familyTable 63).drop 2416).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2432 :
    (((familyTable 63).drop 2432).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2448 :
    (((familyTable 63).drop 2448).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2464 :
    (((familyTable 63).drop 2464).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2480 :
    (((familyTable 63).drop 2480).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
