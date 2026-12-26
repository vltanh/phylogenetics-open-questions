module

public import SixTaxonRoot.Defs
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SixTaxonRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact successful-history counts for split mask 3. -/
theorem table_3 : conditionalVector 3 =
    [11 / 75, 1 / 5, 2 / 9, 2 / 9, 1, 1, 1, 0, 1 / 5, 1 / 3, 1 / 3, 0, 1, 1, 0, 0, 1 / 5, 2 / 9, 2 / 9, 2 / 9, 1, 1, 1, 0, 1 / 3, 1 / 3, 1 / 3, 0, 1, 1, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 12. -/
theorem table_12 : conditionalVector 12 =
    [11 / 75, 1 / 5, 2 / 9, 2 / 9, 1 / 5, 1 / 3, 1 / 3, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1 / 5, 2 / 9, 2 / 9, 2 / 9, 1 / 3, 1 / 3, 1 / 3, 0, 1, 1, 1, 0, 1, 1, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 48. -/
theorem table_48 : conditionalVector 48 =
    [11 / 75, 1 / 5, 1 / 3, 1, 1 / 5, 1 / 3, 1, 0, 1 / 5, 1 / 3, 1, 0, 1 / 3, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 5. -/
theorem table_5 : conditionalVector 5 =
    [11 / 75, 1 / 5, 2 / 9, 2 / 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 / 5, 2 / 9, 2 / 9, 2 / 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 17. -/
theorem table_17 : conditionalVector 17 =
    [11 / 75, 1 / 10, 1 / 18, 0, 0, 0, 0, 0, 1 / 5, 1 / 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 20. -/
theorem table_20 : conditionalVector 20 =
    [11 / 75, 1 / 10, 1 / 18, 0, 1 / 5, 1 / 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 7. -/
theorem table_7 : conditionalVector 7 =
    [2 / 25, 1 / 10, 1 / 6, 1 / 6, 1 / 5, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 / 5, 1 / 6, 1 / 6, 1 / 6, 1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 13. -/
theorem table_13 : conditionalVector 13 =
    [2 / 25, 1 / 10, 1 / 6, 1 / 6, 0, 0, 0, 0, 1 / 5, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 1 / 5, 1 / 6, 1 / 6, 1 / 6, 0, 0, 0, 0, 1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Exact successful-history counts for split mask 19. -/
theorem table_19 : conditionalVector 19 =
    [2 / 25, 1 / 15, 1 / 27, 0, 1 / 5, 1 / 9, 0, 0, 1 / 5, 1 / 9, 0, 0, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end SixTaxonRoot
