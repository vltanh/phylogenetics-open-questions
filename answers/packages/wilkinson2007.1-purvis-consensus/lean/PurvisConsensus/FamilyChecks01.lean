import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked0192 :
    (((familyTable 63).drop 192).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0208 :
    (((familyTable 63).drop 208).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0224 :
    (((familyTable 63).drop 224).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0240 :
    (((familyTable 63).drop 240).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0256 :
    (((familyTable 63).drop 256).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0272 :
    (((familyTable 63).drop 272).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0288 :
    (((familyTable 63).drop 288).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0304 :
    (((familyTable 63).drop 304).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0320 :
    (((familyTable 63).drop 320).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0336 :
    (((familyTable 63).drop 336).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0352 :
    (((familyTable 63).drop 352).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0368 :
    (((familyTable 63).drop 368).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
