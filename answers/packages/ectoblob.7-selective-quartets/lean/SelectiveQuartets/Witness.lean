module

public import SelectiveQuartets.Defs

@[expose] public noncomputable section

open SelectiveQuartets Finset
open scoped Classical

namespace SelectiveQuartetsProof

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem witness_selection :
    (∑ x ∈ Finset.range 13, ∑ y ∈ (Finset.range (13 - x)).filter (witnessGuide x),
         witnessWeight x y) = 29686272 := by
  decide +kernel

theorem witness_rejection :
    (∑ x ∈ Finset.range 13,
        ∑ y ∈ (Finset.range (13 - x)).filter (fun y =>
          witnessGuide x y ∧ equalityRejectsAtFivePercent x y), witnessWeight x y) = 3784704 := by
  decide +kernel

end SelectiveQuartetsProof
