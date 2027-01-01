module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

theorem log_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    (∀ x, 0 ≤ potential w z x) ∧
      drift (heat w k) (potential w z) z (2*n) (g / (4*n)) := by
  sorry


end NNISPRGap
