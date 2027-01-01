module

public import NNISPRGap.Resample

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem many_changes {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    (∑ z, if 2 ≤ (flips z).card then massAt a z else 0) ≤ total a ^ 2 := by
  sorry

theorem some_changes {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    (∑ z, if 1 ≤ (flips z).card then massAt a z else 0) ≤ total a := by
  sorry


end NNISPRGap
