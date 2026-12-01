module

public import CircularRadius.Finite.Star3

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem star_certificate_4 : ∀ i : SystemId,
    system (starIndex 4 i) = relabelSystem (Equiv.swap 0 4) (system i) ∧
    ∀ p : Coord, coefficients (starIndex 4 i) ((Equiv.swap 0 4) p.1, (Equiv.swap 0 4) p.2) = coefficients i p := by
  rw [← coefficient_table_correct]
  intro i
  fin_cases i <;> decide +kernel

end CircularRadius
