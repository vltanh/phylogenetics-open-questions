module

public import NNISPRGap.Site

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem change_valid {a : ℝ} (ha : a ∈ Set.Icc 0 (3/4 : ℝ)) :
    pmf (change a) ∧ ∀ c, change a c ≤ 1-a := by
  sorry

theorem assignment_law {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    pmf (massAt a) := by
  sorry

theorem site_law {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) : pmf (site f a) := by
  sorry

theorem site_witness {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} (h : f z = x) :
    massAt a z ≤ site f a x := by
  sorry

theorem compare_site {E X : Type} [Fintype E] {a b : E → ℝ} (ha : legal a)
    (f : Report E X) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e c, r * change (a e) c ≤ change (b e) c) :
    r ^ Fintype.card E * site f a x ≤ site f b x := by
  sorry


end NNISPRGap
