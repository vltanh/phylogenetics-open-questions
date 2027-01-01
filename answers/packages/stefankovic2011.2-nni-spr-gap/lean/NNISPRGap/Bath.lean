module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem heat_chain {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ}
    (hw : ∀ x, 0 < w x) (hk : blocks n k) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) := by
  sorry

theorem normalized_pmf {Ω : Type} [Fintype Ω] {w : Distribution Ω}
    (hw : ∀ x, 0 < w x) (z : Ω) : pmf (normalized w) := by
  sorry


end NNISPRGap
