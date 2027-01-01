module

public import NNISPRGap.Apply
public import NNISPRGap.LongRun

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem fixed_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    {μ : Ω → Measure (E → ℝ)} (hμ : ∀ x, prior (μ x)) :
    ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  sorry


end NNISPRGap
