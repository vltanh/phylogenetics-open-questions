module

public import NNISPRGap.Small

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem diagonals {E : Type} {a : E → ℝ} (ha : legal a) (S : Finset E) :
    1 - (∑ e ∈ S, a e) ≤ (∏ e ∈ S, (1 - a e)) ∧
    (∏ e ∈ S, (1 - a e)) ≤ 1 - (∑ e ∈ S, a e) + (∑ e ∈ S, a e)^2 := by
  sorry

theorem reconstruction {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} (h : f z = x)
    {b : ℝ} (hb : 0 ≤ b) (hz : ∀ e ∈ flips z, b ≤ a e) :
    (b/3) ^ (flips z).card * (1 - total a) ≤ site f a x := by
  sorry

theorem one_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} {i : E} (hz : flips z = {i})
    (h : ∀ y, f y = x → (flips y).card < 2 → y = z) :
    site f a x ≤ a i/3 + total a ^ 2 := by
  sorry

theorem no_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (h : ∀ y, f y = f 0 → (flips y).card < 2 → y = 0) :
    1 - total a ≤ site f a (f 0) ∧ site f a (f 0) ≤ 1 - total a + 2 * total a ^ 2 := by
  sorry


end NNISPRGap
