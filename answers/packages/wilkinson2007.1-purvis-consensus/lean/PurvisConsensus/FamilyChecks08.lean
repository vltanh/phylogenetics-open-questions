import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked1536 :
    (((familyTable 63).drop 1536).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1552 :
    (((familyTable 63).drop 1552).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1568 :
    (((familyTable 63).drop 1568).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1584 :
    (((familyTable 63).drop 1584).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1600 :
    (((familyTable 63).drop 1600).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1616 :
    (((familyTable 63).drop 1616).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1632 :
    (((familyTable 63).drop 1632).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1648 :
    (((familyTable 63).drop 1648).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1664 :
    (((familyTable 63).drop 1664).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1680 :
    (((familyTable 63).drop 1680).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1696 :
    (((familyTable 63).drop 1696).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1712 :
    (((familyTable 63).drop 1712).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
