module

public import CircularRadius.Finite.Coefficient05

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_18 : ∀ p : Coord,
    tableCoefficients coefficientTable 18 p = coefficients 18 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_19 : ∀ p : Coord,
    tableCoefficients coefficientTable 19 p = coefficients 19 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_20 : ∀ p : Coord,
    tableCoefficients coefficientTable 20 p = coefficients 20 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
