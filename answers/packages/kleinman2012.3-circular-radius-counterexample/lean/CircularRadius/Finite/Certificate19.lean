module

public import CircularRadius.Finite.Certificate18

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem boundary_error_attained : ∃ p : Coord, |metricS3 p - metricU3 p| = 2 := by decide +kernel

end CircularRadius
