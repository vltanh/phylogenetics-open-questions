module

public import CircularRadius.Finite.Coefficient02

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_9 : ∀ p : Coord,
    tableCoefficients coefficientTable 9 p = coefficients 9 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_10 : ∀ p : Coord,
    tableCoefficients coefficientTable 10 p = coefficients 10 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_11 : ∀ p : Coord,
    tableCoefficients coefficientTable 11 p = coefficients 11 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
