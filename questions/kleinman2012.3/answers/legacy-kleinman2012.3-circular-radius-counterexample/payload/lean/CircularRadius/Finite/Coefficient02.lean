module

public import CircularRadius.Finite.Coefficient01

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_6 : ∀ p : Coord,
    tableCoefficients coefficientTable 6 p = coefficients 6 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_7 : ∀ p : Coord,
    tableCoefficients coefficientTable 7 p = coefficients 7 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_8 : ∀ p : Coord,
    tableCoefficients coefficientTable 8 p = coefficients 8 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
