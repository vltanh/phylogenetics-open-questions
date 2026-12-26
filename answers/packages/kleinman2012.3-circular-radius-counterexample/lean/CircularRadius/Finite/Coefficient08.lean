module

public import CircularRadius.Finite.Coefficient07

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_24 : ∀ p : Coord,
    tableCoefficients coefficientTable 24 p = coefficients 24 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_25 : ∀ p : Coord,
    tableCoefficients coefficientTable 25 p = coefficients 25 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_26 : ∀ p : Coord,
    tableCoefficients coefficientTable 26 p = coefficients 26 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
