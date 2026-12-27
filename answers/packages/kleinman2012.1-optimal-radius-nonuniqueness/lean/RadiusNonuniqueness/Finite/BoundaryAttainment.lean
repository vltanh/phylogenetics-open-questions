import RadiusNonuniqueness.Finite.BoundaryError

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem boundary_error_attained :
    ∃ p : Coord, |unitMetric witnessT p - unitMetric witnessU p| = 1 := by
  decide +kernel

end RadiusNonuniqueness
