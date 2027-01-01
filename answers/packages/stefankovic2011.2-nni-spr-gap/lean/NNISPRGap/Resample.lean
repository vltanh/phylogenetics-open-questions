module

public import NNISPRGap.Product

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem reads_word {E I : Type} [Fintype E] {s : E → I → Bool}
    (hs : ∀ e, ∃ i, s e i = true) : reads (word s) := by
  sorry

theorem resample {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    (i : E) (g : (E → Letter) → ℝ) :
    (∑ z, massAt a z * ∑ t, change (a i) t * g (Function.update z i t)) =
      ∑ z, massAt a z * g z := by
  sorry

theorem edge_bound {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (hf : reads f) (x : X) (i : E) :
    site f a x ≤ 1 - a i := by
  sorry


end NNISPRGap
