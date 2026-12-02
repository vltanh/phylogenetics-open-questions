import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked0000 :
    (((familyTable 63).drop 0).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0016 :
    (((familyTable 63).drop 16).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0032 :
    (((familyTable 63).drop 32).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0048 :
    (((familyTable 63).drop 48).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0064 :
    (((familyTable 63).drop 64).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0080 :
    (((familyTable 63).drop 80).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0096 :
    (((familyTable 63).drop 96).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0112 :
    (((familyTable 63).drop 112).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0128 :
    (((familyTable 63).drop 128).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0144 :
    (((familyTable 63).drop 144).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0160 :
    (((familyTable 63).drop 160).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0176 :
    (((familyTable 63).drop 176).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
