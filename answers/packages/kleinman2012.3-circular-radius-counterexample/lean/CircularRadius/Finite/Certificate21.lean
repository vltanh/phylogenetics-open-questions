module

public import CircularRadius.Finite.Certificate20

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem midpoint_strict_integer : StrictMetricInt midpoint6 := by
  unfold StrictMetricInt
  decide +kernel

end CircularRadius
