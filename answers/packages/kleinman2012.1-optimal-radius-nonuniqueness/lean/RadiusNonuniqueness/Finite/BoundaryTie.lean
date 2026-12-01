import RadiusNonuniqueness.Finite.BoundaryAttainment

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem boundary_tie_certificate :
    integerScore mixture witnessT boundaryTwice =
      integerScore mixture witnessU boundaryTwice := by
  rw [← mixture_table_correct]
  decide +kernel

end RadiusNonuniqueness
