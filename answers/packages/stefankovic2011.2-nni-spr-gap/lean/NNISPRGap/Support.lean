module

public import NNISPRGap.Sampling
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem interior_boxes {E : Type} [Fintype E] {μ : Measure (E → ℝ)} [IsFiniteMeasure μ]
    (h : fullSupport μ) {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) :
    ∃ v : ℝ, 0 < v ∧ ∀ a, legal a → v ≤ μ.real (box a r) := by
  sorry


end NNISPRGap
