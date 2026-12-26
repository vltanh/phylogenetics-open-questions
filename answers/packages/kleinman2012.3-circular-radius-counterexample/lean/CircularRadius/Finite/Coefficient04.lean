module

public import CircularRadius.Finite.Coefficient03

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_12 : ∀ p : Coord,
    tableCoefficients coefficientTable 12 p = coefficients 12 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_13 : ∀ p : Coord,
    tableCoefficients coefficientTable 13 p = coefficients 13 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_14 : ∀ p : Coord,
    tableCoefficients coefficientTable 14 p = coefficients 14 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
