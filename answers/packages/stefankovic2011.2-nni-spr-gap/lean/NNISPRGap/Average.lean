module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

theorem average_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Kernel Ω} {π : Distribution Ω} {V : Ω → ℝ} {z : Ω} {a h L : ℝ}
    (hP : stochastic P) (hπ : pmf π) (hs : stationary P π)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L) (hh : 0 < h) (hd : drift P V z a h)
    (t : ℕ) (ht : 0 < t) (hc : L + 2*a*t ≤ (t:ℝ)*h/8) (x : Ω) :
    tv (run P x t) π ≤ 1/8 := by
  sorry


end NNISPRGap
