module

public import CircularRadius.Finite.Radius11

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_12 : ∀ j : SystemId, (12 : SystemId) ≠ j →
    (∀ s ∈ system 12, 0 ≤ gap coefficients 12 j s) ∧
    0 < normDifference coefficients 12 j ∧
    normDifference coefficients 12 j ≤ 3 * totalSignal coefficients 12 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
