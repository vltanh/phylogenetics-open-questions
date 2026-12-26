module

public import CircularRadius.Finite.Coefficient00

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_3 : ∀ p : Coord,
    tableCoefficients coefficientTable 3 p = coefficients 3 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_4 : ∀ p : Coord,
    tableCoefficients coefficientTable 4 p = coefficients 4 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_5 : ∀ p : Coord,
    tableCoefficients coefficientTable 5 p = coefficients 5 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
