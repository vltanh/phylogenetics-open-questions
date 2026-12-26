module

public import DiscoSmallDuplication.ScanDefs
import all DiscoSmallDuplication.ScanDefs

public section
namespace DiscoSmallDuplication

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coalescent_start :
    scanTable false separatePairs = weighted 508 848 848 496 ∧
    scanTable false mergedA = weighted 44 60 60 16 ∧
    scanTable false mergedAB = weighted 6 6 6 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem uniform_start :
    scanTable true separatePairs = ⟨840*1604,840*2552,840*2552,2520*464,0⟩ ∧
    scanTable true mergedA = ⟨840*140,2520*60,2520*60,840*40,0⟩ ∧
    scanTable true mergedAB = weighted 6 6 6 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem singleton_symmetry :
    oneSpecies.all (fun g => equalScores (enumerate .internal g) &&
      equalScores (enumerate .trueRoot g) && equalScores (enumerate .allEdges g) &&
      equalScores (scanTable false g) && equalScores (scanTable true g)) = true := by
  decide +kernel

end DiscoSmallDuplication
