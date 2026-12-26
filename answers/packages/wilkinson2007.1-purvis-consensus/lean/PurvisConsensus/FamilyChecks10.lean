import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked1920 :
    (((familyTable 63).drop 1920).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1936 :
    (((familyTable 63).drop 1936).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1952 :
    (((familyTable 63).drop 1952).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1968 :
    (((familyTable 63).drop 1968).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked1984 :
    (((familyTable 63).drop 1984).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2000 :
    (((familyTable 63).drop 2000).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2016 :
    (((familyTable 63).drop 2016).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2032 :
    (((familyTable 63).drop 2032).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2048 :
    (((familyTable 63).drop 2048).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2064 :
    (((familyTable 63).drop 2064).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2080 :
    (((familyTable 63).drop 2080).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2096 :
    (((familyTable 63).drop 2096).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
