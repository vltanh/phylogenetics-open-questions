module

public import CircularRadius.Finite.Radius19

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_20 : ∀ j : SystemId, (20 : SystemId) ≠ j →
    (∀ s ∈ system 20, 0 ≤ gap coefficients 20 j s) ∧
    0 < normDifference coefficients 20 j ∧
    normDifference coefficients 20 j ≤ 3 * totalSignal coefficients 20 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
