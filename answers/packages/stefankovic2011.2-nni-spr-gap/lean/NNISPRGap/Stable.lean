module

public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem constant_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} (hf : isolated f x 0) (hg : g 0 = x)
    {a b : E → ℝ} (ha : legal a) (hb : legal b) (hA : total a ≤ q.H)
    (hB : total b ≤ q.H) (h : total b ≤ total a + 8*q.s) :
    Real.exp (-18*q.s) * site f a x ≤ site g b x := by
  sorry

theorem retained_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} {a b : E → ℝ} (ha : legal a) (hb : legal b)
    (hl : ∀ e, q.δ ≤ a e) (hA : total a ≤ q.H) (hB : total b ≤ q.H)
    (h : preserved f g a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  sorry


end NNISPRGap
