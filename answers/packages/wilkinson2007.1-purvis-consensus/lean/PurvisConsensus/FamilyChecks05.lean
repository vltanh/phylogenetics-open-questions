import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked0960 :
    (((familyTable 63).drop 960).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0976 :
    (((familyTable 63).drop 976).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0992 :
    (((familyTable 63).drop 992).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1008 :
    (((familyTable 63).drop 1008).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1024 :
    (((familyTable 63).drop 1024).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1040 :
    (((familyTable 63).drop 1040).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1056 :
    (((familyTable 63).drop 1056).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1072 :
    (((familyTable 63).drop 1072).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1088 :
    (((familyTable 63).drop 1088).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1104 :
    (((familyTable 63).drop 1104).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1120 :
    (((familyTable 63).drop 1120).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1136 :
    (((familyTable 63).drop 1136).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
