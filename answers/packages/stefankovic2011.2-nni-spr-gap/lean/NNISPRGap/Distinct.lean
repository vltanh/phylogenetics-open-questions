module

public import NNISPRGap.Columns

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem columns_valid (x : Row) :
    (∀ e, ∃ i, columns x e i = true) ∧ Function.Injective (columns x) := by
  revert x
  decide

theorem signals_valid :
    (∀ e, ∃ i, signal e i = true) ∧ Function.Injective signal ∧
      (∀ i, halfUnits i ≤ 3) := by
  decide

private theorem pattern_support {v : Column} {t : Letter} (ht : t ≠ 0) (i : Tip) :
    pattern v t i ≠ 0 ↔ v i = true := by
  simp [pattern, ht]

theorem pattern_nonzero {v : Column} (h : ∃ i, v i = true) {t : Letter} (ht : t ≠ 0) :
    pattern v t ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  exact fun he => (pattern_support (v := v) ht i).mpr hi (congrFun he i)

theorem pattern_eq {v w : Column} (h : ∃ i, v i = true) {t u : Letter}
    (ht : t ≠ 0) (hu : u ≠ 0) (he : pattern v t = pattern w u) :
    v = w ∧ t = u := by
  have hvw : v = w := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [← pattern_support ht, ← pattern_support hu, he]
  subst w
  obtain ⟨i, hi⟩ := h
  exact ⟨rfl, by simpa [pattern, hi] using congrFun he i⟩

theorem group5_excludes (i : Split) : ¬ group5 i 0 := by
  rintro ⟨t, ht, he⟩
  exact pattern_nonzero (signals_valid.1 i) ht he.symm

theorem group5_disjoint (x : Observed) (i j : Split) (h : group5 i x) (k : group5 j x) :
    i = j := by
  obtain ⟨t, ht, hx⟩ := h
  obtain ⟨u, hu, hy⟩ := k
  exact signals_valid.2.1 (pattern_eq (signals_valid.1 i) ht hu (hx.symm.trans hy)).1

end NNISPRGap
