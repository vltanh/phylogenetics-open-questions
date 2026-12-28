import RadiusNonuniqueness.Finite.WitnessRunnerups

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem witness_triangle_slack :
    (∀ i j k : Taxon, i ≠ j → j ≠ k → i ≠ k →
      1 ≤ witnessData (i, j) + witnessData (j, k) - witnessData (i, k)) ∧
    (∃ i j k : Taxon, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      witnessData (i, j) + witnessData (j, k) - witnessData (i, k) = 1) := by
  decide +kernel

end RadiusNonuniqueness
