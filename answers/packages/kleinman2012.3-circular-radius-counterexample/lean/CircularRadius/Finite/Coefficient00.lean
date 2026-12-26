module

public import CircularRadius.Finite.Certificate07

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_row_0 : ∀ p : Coord,
    tableCoefficients coefficientTable 0 p = coefficients 0 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_1 : ∀ p : Coord,
    tableCoefficients coefficientTable 1 p = coefficients 1 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

theorem coefficient_row_2 : ∀ p : Coord,
    tableCoefficients coefficientTable 2 p = coefficients 2 p := by
  simp only [coefficients, rawCoefficient, compatibleTours_eq]
  intro p
  fin_cases p <;> decide +kernel

end CircularRadius
