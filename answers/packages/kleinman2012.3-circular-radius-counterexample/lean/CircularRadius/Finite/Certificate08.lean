module

public import CircularRadius.Finite.Coefficient09

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem coefficient_table_correct : tableCoefficients coefficientTable = coefficients := by
  funext i p
  fin_cases i
  · exact coefficient_row_0 p
  · exact coefficient_row_1 p
  · exact coefficient_row_2 p
  · exact coefficient_row_3 p
  · exact coefficient_row_4 p
  · exact coefficient_row_5 p
  · exact coefficient_row_6 p
  · exact coefficient_row_7 p
  · exact coefficient_row_8 p
  · exact coefficient_row_9 p
  · exact coefficient_row_10 p
  · exact coefficient_row_11 p
  · exact coefficient_row_12 p
  · exact coefficient_row_13 p
  · exact coefficient_row_14 p
  · exact coefficient_row_15 p
  · exact coefficient_row_16 p
  · exact coefficient_row_17 p
  · exact coefficient_row_18 p
  · exact coefficient_row_19 p
  · exact coefficient_row_20 p
  · exact coefficient_row_21 p
  · exact coefficient_row_22 p
  · exact coefficient_row_23 p
  · exact coefficient_row_24 p
  · exact coefficient_row_25 p
  · exact coefficient_row_26 p
  · exact coefficient_row_27 p
  · exact coefficient_row_28 p
  · exact coefficient_row_29 p

end CircularRadius
