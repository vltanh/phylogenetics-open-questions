module

public import CircularRadius.Finite.Coefficient06

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_21 : ∀ p : Coord,
    tableCoefficients coefficientTable 21 p = coefficients 21 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_22 : ∀ p : Coord,
    tableCoefficients coefficientTable 22 p = coefficients 22 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_23 : ∀ p : Coord,
    tableCoefficients coefficientTable 23 p = coefficients 23 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
