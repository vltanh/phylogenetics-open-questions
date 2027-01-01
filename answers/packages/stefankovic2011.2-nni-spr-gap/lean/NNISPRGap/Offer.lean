module

public import NNISPRGap.Construction
public import NNISPRGap.Bath

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem uniform_proposal {Ω : Type} [Fintype Ω] {n : ℕ} {k : Finset Ω → ℝ}
    (hn : 0 < n) (hk : blocks n k) :
    stochastic (proposal k) ∧ (∀ x y, proposal k x y = proposal k y x) ∧
    ∀ x y, share k x y → 1/(8*(n:ℝ)^2) ≤ proposal k x y := by
  sorry


end NNISPRGap
