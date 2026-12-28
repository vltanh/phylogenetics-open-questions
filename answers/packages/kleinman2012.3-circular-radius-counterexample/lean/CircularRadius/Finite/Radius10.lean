module

public import CircularRadius.Finite.Radius09

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_10 : ∀ j : SystemId, (10 : SystemId) ≠ j →
    (∀ s ∈ system 10, 0 ≤ gap coefficients 10 j s) ∧
    0 < normDifference coefficients 10 j ∧
    normDifference coefficients 10 j ≤ 3 * totalSignal coefficients 10 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
