module

public import CircularRadius.Finite.Radius23

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_24 : ∀ j : SystemId, (24 : SystemId) ≠ j →
    (∀ s ∈ system 24, 0 ≤ gap coefficients 24 j s) ∧
    0 < normDifference coefficients 24 j ∧
    normDifference coefficients 24 j ≤ 3 * totalSignal coefficients 24 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
