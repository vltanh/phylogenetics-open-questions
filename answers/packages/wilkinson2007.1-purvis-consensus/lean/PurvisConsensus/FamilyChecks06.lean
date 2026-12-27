import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked1152 :
    (((familyTable 63).drop 1152).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1168 :
    (((familyTable 63).drop 1168).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1184 :
    (((familyTable 63).drop 1184).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1200 :
    (((familyTable 63).drop 1200).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1216 :
    (((familyTable 63).drop 1216).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1232 :
    (((familyTable 63).drop 1232).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1248 :
    (((familyTable 63).drop 1248).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1264 :
    (((familyTable 63).drop 1264).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1280 :
    (((familyTable 63).drop 1280).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1296 :
    (((familyTable 63).drop 1296).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1312 :
    (((familyTable 63).drop 1312).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1328 :
    (((familyTable 63).drop 1328).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
