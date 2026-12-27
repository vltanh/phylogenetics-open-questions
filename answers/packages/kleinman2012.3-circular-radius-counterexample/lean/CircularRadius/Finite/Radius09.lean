module

public import CircularRadius.Finite.Radius08

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_9 : ∀ j : SystemId, (9 : SystemId) ≠ j →
    (∀ s ∈ system 9, 0 ≤ gap coefficients 9 j s) ∧
    0 < normDifference coefficients 9 j ∧
    normDifference coefficients 9 j ≤ 3 * totalSignal coefficients 9 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
