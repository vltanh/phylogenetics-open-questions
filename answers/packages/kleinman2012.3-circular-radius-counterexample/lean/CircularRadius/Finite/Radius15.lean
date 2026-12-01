module

public import CircularRadius.Finite.Radius14

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_15 : ∀ j : SystemId, (15 : SystemId) ≠ j →
    (∀ s ∈ system 15, 0 ≤ gap coefficients 15 j s) ∧
    0 < normDifference coefficients 15 j ∧
    normDifference coefficients 15 j ≤ 3 * totalSignal coefficients 15 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
