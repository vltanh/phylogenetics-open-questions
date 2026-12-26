module

public import CircularRadius.Finite.Radius29

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_certificate : Certified coefficients := by
  intro i
  fin_cases i
  · exact radius_row_0
  · exact radius_row_1
  · exact radius_row_2
  · exact radius_row_3
  · exact radius_row_4
  · exact radius_row_5
  · exact radius_row_6
  · exact radius_row_7
  · exact radius_row_8
  · exact radius_row_9
  · exact radius_row_10
  · exact radius_row_11
  · exact radius_row_12
  · exact radius_row_13
  · exact radius_row_14
  · exact radius_row_15
  · exact radius_row_16
  · exact radius_row_17
  · exact radius_row_18
  · exact radius_row_19
  · exact radius_row_20
  · exact radius_row_21
  · exact radius_row_22
  · exact radius_row_23
  · exact radius_row_24
  · exact radius_row_25
  · exact radius_row_26
  · exact radius_row_27
  · exact radius_row_28
  · exact radius_row_29

end CircularRadius
