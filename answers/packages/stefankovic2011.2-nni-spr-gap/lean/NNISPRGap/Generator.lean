module

public import NNISPRGap.Source
public import NNISPRGap.BasicEstimates
public import NNISPRGap.Parameters

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem jump_error {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (3/4)) :
    jump t ∈ Set.Icc (0:ℝ) (3/4) ∧ jump t ≤ t ∧ |jump t - t| ≤ 2*t^2 := by
  sorry

theorem edge_errors {E X R : Type} [Fintype E] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (S : Component E D) :
    legal (edgeLaw S q.s) ∧ total (edgeLaw S q.s) ≤ q.H ∧
    ∀ e, |edgeLaw S q.s e - q.s*S.coeff e| ≤ 2*q.H^2 := by
  sorry

theorem tiny_noise {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧ 100000 * (n:ℝ) * q.H^2 ≤ q.s := by
  sorry


end NNISPRGap
