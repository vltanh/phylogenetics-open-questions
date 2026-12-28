module

public import CircularRadius.Finite.Radius27

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_28 : ∀ j : SystemId, (28 : SystemId) ≠ j →
    (∀ s ∈ system 28, 0 ≤ gap coefficients 28 j s) ∧
    0 < normDifference coefficients 28 j ∧
    normDifference coefficients 28 j ≤ 3 * totalSignal coefficients 28 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
