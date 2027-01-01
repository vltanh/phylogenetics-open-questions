module

public import NNISPRGap.Sampling
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem uniform_probability {E : Type} [Fintype E] :
    IsProbabilityMeasure (uniformJC E) ∧ ∀ᵐ a ∂(uniformJC E), legal a := by
  sorry

theorem uniform_box {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (uniformJC E).real (box a r) = (1-r)^Fintype.card E := by
  sorry

theorem uniform_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (1-r)^Fintype.card E * r^(Fintype.card E * N) * peak f d ≤
    integrated f d (uniformJC E) ∧ integrated f d (uniformJC E) ≤ peak f d := by
  sorry


end NNISPRGap
