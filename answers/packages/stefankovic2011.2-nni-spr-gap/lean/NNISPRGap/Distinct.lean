module

public import NNISPRGap.Columns

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem columns_valid (x : Row) :
    (∀ e, ∃ i, columns x e i = true) ∧ Function.Injective (columns x) := by
  sorry

theorem signals_valid :
    (∀ e, ∃ i, signal e i = true) ∧ Function.Injective signal ∧
      (∀ i, halfUnits i ≤ 3) := by
  sorry

theorem pattern_nonzero {v : Column} (h : ∃ i, v i = true) {t : Letter} (ht : t ≠ 0) :
    pattern v t ≠ 0 := by
  sorry

theorem pattern_eq {v w : Column} (h : ∃ i, v i = true) {t u : Letter}
    (ht : t ≠ 0) (hu : u ≠ 0) (he : pattern v t = pattern w u) :
    v = w ∧ t = u := by
  sorry

theorem group5_excludes (i : Split) : ¬ group5 i 0 := by
  sorry

theorem group5_disjoint (x : Observed) (i j : Split) (h : group5 i x) (k : group5 j x) :
    i = j := by
  sorry


end NNISPRGap
