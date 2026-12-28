module

public import CircularRadius.Finite.Radius22

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_23 : ∀ j : SystemId, (23 : SystemId) ≠ j →
    (∀ s ∈ system 23, 0 ≤ gap coefficients 23 j s) ∧
    0 < normDifference coefficients 23 j ∧
    normDifference coefficients 23 j ≤ 3 * totalSignal coefficients 23 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
