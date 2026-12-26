import RadiusNonuniqueness.Finite.WitnessMetric

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem witness_topologies :
    topology witnessT = {6, 9, 25} ∧
    topology witnessU = {9, 25, 29} ∧ witnessT ≠ witnessU := by
  decide +kernel

end RadiusNonuniqueness
