module

public import CircularRadius.Finite.Radius10

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_11 : ∀ j : SystemId, (11 : SystemId) ≠ j →
    (∀ s ∈ system 11, 0 ≤ gap coefficients 11 j s) ∧
    0 < normDifference coefficients 11 j ∧
    normDifference coefficients 11 j ≤ 3 * totalSignal coefficients 11 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
