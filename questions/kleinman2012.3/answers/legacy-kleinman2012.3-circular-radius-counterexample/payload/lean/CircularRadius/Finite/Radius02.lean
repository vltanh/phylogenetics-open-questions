module

public import CircularRadius.Finite.Radius01

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_2 : ∀ j : SystemId, (2 : SystemId) ≠ j →
    (∀ s ∈ system 2, 0 ≤ gap coefficients 2 j s) ∧
    0 < normDifference coefficients 2 j ∧
    normDifference coefficients 2 j ≤ 3 * totalSignal coefficients 2 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
