import RadiusNonuniqueness.Finite.TrivialSplits

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem witness_is_metric : StrictMetric witnessData := by
  unfold StrictMetric
  decide +kernel

end RadiusNonuniqueness
