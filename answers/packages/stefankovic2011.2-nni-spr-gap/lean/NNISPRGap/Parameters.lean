module

public import NNISPRGap.Scale

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem scale_exists {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧
      q.δ = Real.exp (-L-L/10000) ∧ q.T = Real.exp (-L+L/20000) ∧
      q.H = Real.exp (-L+L/10000) := by
  sorry


end NNISPRGap
