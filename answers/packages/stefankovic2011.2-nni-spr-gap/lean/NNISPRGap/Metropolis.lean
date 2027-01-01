module

public import NNISPRGap.Acceptance
public import NNISPRGap.Rejection
public import NNISPRGap.Average
public import NNISPRGap.Drift

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem metropolis_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (metropolis w (proposal k)) ∧
    stationary (metropolis w (proposal k)) (normalized w) ∧
    ∀ x, tv (run (metropolis w (proposal k)) x (128*D*n^4)) (normalized w) ≤ 1/8 := by
  sorry


end NNISPRGap
