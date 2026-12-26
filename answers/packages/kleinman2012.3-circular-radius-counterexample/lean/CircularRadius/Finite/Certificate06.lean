module

public import CircularRadius.Finite.Circularity09

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem closed_circular_systems :
    ∀ (i : SystemId) (s : Fin 16), s.val ≠ 0 →
      (s.val ∈ system i ↔ ∀ c ∈ compatibleTours i, crossings c s.val = 4) := by
  intro i
  fin_cases i
  · exact circularity_row_0
  · exact circularity_row_1
  · exact circularity_row_2
  · exact circularity_row_3
  · exact circularity_row_4
  · exact circularity_row_5
  · exact circularity_row_6
  · exact circularity_row_7
  · exact circularity_row_8
  · exact circularity_row_9
  · exact circularity_row_10
  · exact circularity_row_11
  · exact circularity_row_12
  · exact circularity_row_13
  · exact circularity_row_14
  · exact circularity_row_15
  · exact circularity_row_16
  · exact circularity_row_17
  · exact circularity_row_18
  · exact circularity_row_19
  · exact circularity_row_20
  · exact circularity_row_21
  · exact circularity_row_22
  · exact circularity_row_23
  · exact circularity_row_24
  · exact circularity_row_25
  · exact circularity_row_26
  · exact circularity_row_27
  · exact circularity_row_28
  · exact circularity_row_29

end CircularRadius
