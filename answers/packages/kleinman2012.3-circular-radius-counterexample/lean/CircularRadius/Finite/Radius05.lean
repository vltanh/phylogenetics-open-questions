module

public import CircularRadius.Finite.Radius04

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_5 : ∀ j : SystemId, (5 : SystemId) ≠ j →
    (∀ s ∈ system 5, 0 ≤ gap coefficients 5 j s) ∧
    0 < normDifference coefficients 5 j ∧
    normDifference coefficients 5 j ≤ 3 * totalSignal coefficients 5 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
