module

public import CircularRadius.Finite.SymmetryData

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem star_certificate_0 : ∀ i : SystemId,
    system (starIndex 0 i) = relabelSystem (Equiv.swap 0 0) (system i) ∧
    ∀ p : Coord, coefficients (starIndex 0 i) ((Equiv.swap 0 0) p.1, (Equiv.swap 0 0) p.2) = coefficients i p := by
  rw [← coefficient_table_correct]
  intro i
  fin_cases i <;> decide +kernel

end CircularRadius
