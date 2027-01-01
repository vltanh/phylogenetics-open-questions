module

public import NNISPRGap.Offer

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem metropolis_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    drift (metropolis w (proposal k)) (potential w z) z 1 (g/(8*(n:ℝ)^2)) := by
  sorry


end NNISPRGap
