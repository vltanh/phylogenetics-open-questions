module

public import OneComponentNormal.CountingDefs
public import OneComponentNormal.Basic

@[expose] public section

namespace OneComponentNormal.Core

/-- `lem:normal` Normality excludes all comparable equal marks. -/
theorem normal_iff_no_comparable_equal_marks (t : Core) :
    t.Normal ↔ ∀ r, ¬ Above t r r := by
  induction t with
  | leaf a =>
    constructor
    · intro _ r h; cases h
    · intro _; trivial
  | mark x t ih =>
    constructor
    · intro hn r h
      cases h with
      | top => exact hn.1 (by assumption)
      | downMark => exact ih.mp hn.2 r (by assumption)
    · intro h
      constructor
      · intro hx
        exact h x (Above.top x x t hx)
      · apply ih.mpr
        intro r hr
        exact h r (Above.downMark x hr)
  | fork t u iht ihu =>
    constructor
    · intro hn r h
      cases h with
      | left ht => exact iht.mp hn.1 r ht
      | right hu => exact ihu.mp hn.2 r hu
    · intro h
      constructor
      · apply iht.mpr
        intro r hr
        exact h r (Above.left hr)
      · apply ihu.mpr
        intro r hr
        exact h r (Above.right hr)

end OneComponentNormal.Core
