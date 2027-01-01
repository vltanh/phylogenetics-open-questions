module

public import NNISPRGap.Zero
public import NNISPRGap.Suppress
public import NNISPRGap.BasicEstimates
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem projection_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {f g : Report E X} {x : X} {a b : E → ℝ}
    (ha : legal a) (hb : legal b) (hB : total b ≤ q.H) (h : projection f g q.s a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  sorry


end NNISPRGap
