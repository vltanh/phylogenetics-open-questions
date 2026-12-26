module

public import CircularRadius.Finite.Radius17

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_18 : ∀ j : SystemId, (18 : SystemId) ≠ j →
    (∀ s ∈ system 18, 0 ≤ gap coefficients 18 j s) ∧
    0 < normDifference coefficients 18 j ∧
    normDifference coefficients 18 j ≤ 3 * totalSignal coefficients 18 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
