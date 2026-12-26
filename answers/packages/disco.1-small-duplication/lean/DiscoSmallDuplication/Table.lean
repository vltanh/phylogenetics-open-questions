module

public import DiscoSmallDuplication.RootDefs
import all DiscoSmallDuplication.RootDefs

public section
namespace DiscoSmallDuplication

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trueRoot_tally :
    enumerate .trueRoot separatePairs = weighted 452 420 420 1408 ∧
    enumerate .trueRoot mergedA = weighted 38 38 38 66 ∧
    enumerate .trueRoot mergedAB = weighted 6 6 6 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem internal_tally :
    enumerate .internal separatePairs = weighted 492 840 840 528 ∧
    enumerate .internal mergedA = weighted 36 60 60 24 ∧
    enumerate .internal mergedAB = weighted 6 6 6 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allEdges_tally :
    enumerate .allEdges separatePairs = weighted 588 864 864 384 ∧
    enumerate .allEdges mergedA = weighted 60 60 60 0 ∧
    enumerate .allEdges mergedAB = weighted 6 6 6 0 := by
  decide +kernel

end DiscoSmallDuplication
