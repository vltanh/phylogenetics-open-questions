module

public import CircularRadius.Finite.Certificate19

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem source_metrics_strict : StrictMetricInt metricS3 ∧ StrictMetricInt metricU3 := by
  unfold StrictMetricInt
  decide +kernel

end CircularRadius
