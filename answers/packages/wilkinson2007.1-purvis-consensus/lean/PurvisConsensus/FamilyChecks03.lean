import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked0576 :
    (((familyTable 63).drop 576).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0592 :
    (((familyTable 63).drop 592).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0608 :
    (((familyTable 63).drop 608).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0624 :
    (((familyTable 63).drop 624).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0640 :
    (((familyTable 63).drop 640).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0656 :
    (((familyTable 63).drop 656).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0672 :
    (((familyTable 63).drop 672).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0688 :
    (((familyTable 63).drop 688).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0704 :
    (((familyTable 63).drop 704).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0720 :
    (((familyTable 63).drop 720).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0736 :
    (((familyTable 63).drop 736).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked0752 :
    (((familyTable 63).drop 752).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
