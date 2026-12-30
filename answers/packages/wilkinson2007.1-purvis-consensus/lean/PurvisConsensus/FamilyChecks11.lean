import PurvisConsensus.CheckPrimitives

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem familyRowsChecked2112 :
    (((familyTable 63).drop 2112).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2128 :
    (((familyTable 63).drop 2128).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2144 :
    (((familyTable 63).drop 2144).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2160 :
    (((familyTable 63).drop 2160).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2176 :
    (((familyTable 63).drop 2176).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2192 :
    (((familyTable 63).drop 2192).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2208 :
    (((familyTable 63).drop 2208).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2224 :
    (((familyTable 63).drop 2224).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2240 :
    (((familyTable 63).drop 2240).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2256 :
    (((familyTable 63).drop 2256).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2272 :
    (((familyTable 63).drop 2272).take 16).all checkFamily = true := by
  decide +kernel

theorem familyRowsChecked2288 :
    (((familyTable 63).drop 2288).take 16).all checkFamily = true := by
  decide +kernel

end PurvisConsensus
