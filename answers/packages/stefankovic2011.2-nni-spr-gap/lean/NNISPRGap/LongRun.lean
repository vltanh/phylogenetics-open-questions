module

public import NNISPRGap.Weights
public import NNISPRGap.Support
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem eventual_abundance {n : ℕ} (q : Scale n) :
    ∀ᶠ N : ℕ in Filter.atTop, abundant q N := by
  sorry

theorem eventual_integral {E X : Type} [Fintype E] [Fintype X] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {μ : Measure (E → ℝ)} (hμ : prior μ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (f : Report E X) (d : Fin N → X),
      covered q f d (integrated f d μ) := by
  sorry


end NNISPRGap
