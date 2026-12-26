module

public import CircularRadius.Finite.Coefficient08

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_27 : ∀ p : Coord,
    tableCoefficients coefficientTable 27 p = coefficients 27 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_28 : ∀ p : Coord,
    tableCoefficients coefficientTable 28 p = coefficients 28 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_29 : ∀ p : Coord,
    tableCoefficients coefficientTable 29 p = coefficients 29 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
