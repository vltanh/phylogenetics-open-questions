import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked0768 :
    (((familyTable 63).drop 768).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0784 :
    (((familyTable 63).drop 784).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0800 :
    (((familyTable 63).drop 800).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0816 :
    (((familyTable 63).drop 816).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0832 :
    (((familyTable 63).drop 832).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0848 :
    (((familyTable 63).drop 848).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0864 :
    (((familyTable 63).drop 864).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0880 :
    (((familyTable 63).drop 880).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0896 :
    (((familyTable 63).drop 896).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0912 :
    (((familyTable 63).drop 912).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0928 :
    (((familyTable 63).drop 928).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0944 :
    (((familyTable 63).drop 944).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
