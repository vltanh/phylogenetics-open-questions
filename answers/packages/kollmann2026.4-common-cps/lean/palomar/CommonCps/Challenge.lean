module

public import CommonCps.Defs

public section

namespace CommonCps

theorem pick_eq_raw_pick (N : Network) (p : Pair) : N.pick p = N.rawPick p := by
  sorry

theorem common_search_complete (fuel : ℕ) (N T : Network) (S : List Pair)
    (bound : N.arcs.card ≤ fuel) (effective : Effective N S)
    (reduceN : (N.reduce S).arcs = ∅) (reduceT : (T.reduce S).arcs = ∅) :
    HasEffectiveCommonPath fuel N T := by
  sorry

theorem no_common_minimal_of_search_failure (N T : Network)
    (failed : ¬ HasEffectiveCommonPath N.arcs.card N T) : ¬ CommonMinimal N T := by
  sorry

theorem spine_concrete_search_failure :
    ¬ HasEffectiveCommonPath (spineWitness 3).arcs.card (spineWitness 3) (spineTarget 3) := by
  sorry

theorem normal_concrete_search_failure :
    ¬ HasEffectiveCommonPath normalWitness.arcs.card normalWitness normalTarget := by
  sorry

theorem spine_concrete_no_common_minimal : ¬ CommonMinimal (spineWitness 3) (spineTarget 3) := by
  sorry

theorem normal_concrete_no_common_minimal : ¬ CommonMinimal normalWitness normalTarget := by
  sorry

end CommonCps
