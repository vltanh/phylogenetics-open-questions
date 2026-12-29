module

public import CircularRadius.Finite.Certificate11

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_0 : ∀ j : SystemId, (0 : SystemId) ≠ j →
    (∀ s ∈ system 0, 0 ≤ gap coefficients 0 j s) ∧
    0 < normDifference coefficients 0 j ∧
    normDifference coefficients 0 j ≤ 3 * totalSignal coefficients 0 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
