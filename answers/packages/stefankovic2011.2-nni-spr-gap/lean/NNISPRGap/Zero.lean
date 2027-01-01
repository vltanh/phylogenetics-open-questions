module

public import NNISPRGap.Convolution

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem zero_bound {E X : Type} [Fintype E] {b c : E → ℝ} (hb : legal b) (hc : legal c)
    (g : Report E X) (x : X) (B : Finset E) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ e ∉ B, ∀ t, r * change (c e) t ≤ change (b e) t) :
    (∏ e ∈ B, (1-b e)) * r^Fintype.card E * site (g ∘ zeroOn B) c x ≤ site g b x := by
  sorry


end NNISPRGap
