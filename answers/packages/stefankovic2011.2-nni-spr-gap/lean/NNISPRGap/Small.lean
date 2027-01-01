module

public import NNISPRGap.Rare

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem unique_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} (z₀ : E → Letter)
    (h : ∀ z, f z = x → (flips z).card < 2 → z = z₀) :
    site f a x ≤ massAt a z₀ + total a ^ 2 := by
  sorry

theorem absent_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} (h : ∀ z, f z = x → 2 ≤ (flips z).card) :
    site f a x ≤ total a ^ 2 := by
  sorry

theorem varied_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} (h : f 0 ≠ x) : site f a x ≤ total a := by
  sorry


end NNISPRGap
