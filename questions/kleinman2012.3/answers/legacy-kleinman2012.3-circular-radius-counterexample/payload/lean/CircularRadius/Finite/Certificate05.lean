module

public import CircularRadius.Finite.Certificate04

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem tour_counts : allTours.card = 12 ∧
    ∀ i : SystemId, (compatibleTours i).card = 2 := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq, allTours_eq]
  decide +kernel

end CircularRadius
