module

public import CircularRadius.Finite.Radius00

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_1 : ∀ j : SystemId, (1 : SystemId) ≠ j →
    (∀ s ∈ system 1, 0 ≤ gap coefficients 1 j s) ∧
    0 < normDifference coefficients 1 j ∧
    normDifference coefficients 1 j ≤ 3 * totalSignal coefficients 1 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
