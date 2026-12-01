module

public import CircularRadius.Finite.Radius05

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_6 : ∀ j : SystemId, (6 : SystemId) ≠ j →
    (∀ s ∈ system 6, 0 ≤ gap coefficients 6 j s) ∧
    0 < normDifference coefficients 6 j ∧
    normDifference coefficients 6 j ≤ 3 * totalSignal coefficients 6 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
