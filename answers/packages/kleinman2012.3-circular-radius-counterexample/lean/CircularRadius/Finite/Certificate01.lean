module

public import CircularRadius.Finite.Certificate00

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem orbit_card : orbit.card = 30 := by
  rw [orbit, permutation_universe]
  decide +kernel

end CircularRadius
