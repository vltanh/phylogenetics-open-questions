module

public import NNISPRGap.Weights
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem enough {n N : ℕ} (q : Scale n) (hN : abundant q N) :
    0 < N ∧ 256*(n:ℝ)^2 ≤ gap q N := by
  sorry

theorem log_budget {n N m : ℕ} (q : Scale n) (h : q.s = Real.exp (-q.L))
    (hm : m ≤ 2*n) (hN : abundant q N) :
    (m:ℝ)*(1 + Real.log ((N:ℝ)+1)) ≤ gap q N := by
  sorry


end NNISPRGap
