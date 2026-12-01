module

public import CircularRadius.Finite.Radius02

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_3 : ∀ j : SystemId, (3 : SystemId) ≠ j →
    (∀ s ∈ system 3, 0 ≤ gap coefficients 3 j s) ∧
    0 < normDifference coefficients 3 j ∧
    normDifference coefficients 3 j ≤ 3 * totalSignal coefficients 3 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
