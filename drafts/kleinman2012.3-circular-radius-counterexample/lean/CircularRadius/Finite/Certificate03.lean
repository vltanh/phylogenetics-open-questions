module

public import CircularRadius.Finite.Certificate02

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem system_subset_universe : ∀ i : SystemId, system i ⊆ splitUniverse := by
  decide +kernel

end CircularRadius
