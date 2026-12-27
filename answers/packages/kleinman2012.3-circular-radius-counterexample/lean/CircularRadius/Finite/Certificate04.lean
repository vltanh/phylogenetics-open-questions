module

public import CircularRadius.Finite.Certificate03

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem system_card : ∀ i : SystemId, (system i).card = 8 := by decide +kernel

end CircularRadius
