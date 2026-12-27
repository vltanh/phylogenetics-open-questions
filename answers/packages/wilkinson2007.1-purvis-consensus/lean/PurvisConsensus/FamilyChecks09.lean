import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked1728 :
    (((familyTable 63).drop 1728).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1744 :
    (((familyTable 63).drop 1744).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1760 :
    (((familyTable 63).drop 1760).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1776 :
    (((familyTable 63).drop 1776).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1792 :
    (((familyTable 63).drop 1792).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1808 :
    (((familyTable 63).drop 1808).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1824 :
    (((familyTable 63).drop 1824).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1840 :
    (((familyTable 63).drop 1840).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1856 :
    (((familyTable 63).drop 1856).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1872 :
    (((familyTable 63).drop 1872).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1888 :
    (((familyTable 63).drop 1888).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1904 :
    (((familyTable 63).drop 1904).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
