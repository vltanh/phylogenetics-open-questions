module

public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem scored_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} {a b : E → ℝ} (ha : legal a) (hb : legal b)
    (hA : total a ≤ q.H) (hB : total b ≤ q.H)
    {k l : ℕ} (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2)
    (h : cutRealization f g q.s b x k l) :
    Real.exp (((k:ℝ)-l-1/1000)*q.L) * site f a x ≤ site g b x := by
  sorry


end NNISPRGap
