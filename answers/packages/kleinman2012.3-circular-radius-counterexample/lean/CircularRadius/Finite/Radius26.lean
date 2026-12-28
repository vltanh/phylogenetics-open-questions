module

public import CircularRadius.Finite.Radius25

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_26 : ∀ j : SystemId, (26 : SystemId) ≠ j →
    (∀ s ∈ system 26, 0 ≤ gap coefficients 26 j s) ∧
    0 < normDifference coefficients 26 j ∧
    normDifference coefficients 26 j ≤ 3 * totalSignal coefficients 26 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
