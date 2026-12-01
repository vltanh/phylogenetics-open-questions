module

public import CircularRadius.Finite.Certificate21

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem midpoint_integer_scores :
    integerScore coefficients witnessS midpoint6 = 444 ∧
    integerScore coefficients witnessU midpoint6 = 444 ∧
    ∀ i : SystemId, 444 ≤ integerScore coefficients i midpoint6 := by
  rw [← coefficient_table_correct]
  decide +kernel

end CircularRadius
