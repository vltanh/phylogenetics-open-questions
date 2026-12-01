module

public import CircularRadius.Finite.Coefficient04

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_15 : ∀ p : Coord,
    tableCoefficients coefficientTable 15 p = coefficients 15 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_16 : ∀ p : Coord,
    tableCoefficients coefficientTable 16 p = coefficients 16 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_17 : ∀ p : Coord,
    tableCoefficients coefficientTable 17 p = coefficients 17 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
