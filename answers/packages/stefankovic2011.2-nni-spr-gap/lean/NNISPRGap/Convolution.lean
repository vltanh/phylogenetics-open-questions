module

public import NNISPRGap.Prune
public import NNISPRGap.Resample

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem change_edge {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    (i : E) (p : ℝ) (h : (E → Letter) → ℝ) :
    (∑ z, massAt a z * ∑ t, change p t * h (Function.update z i t)) =
      ∑ z, massAt (Function.update a i p) z * h z := by
  sorry

theorem sum_increments (p r : ℝ) (h : Letter → ℝ) :
    (∑ u, change p u * ∑ v, change r v * h (u + v)) = ∑ t, change (merged p r) t * h t := by
  sorry

theorem merged_range {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (3/4))
    (hr : r ∈ Set.Icc (0:ℝ) (3/4)) :
    max p r ≤ merged p r ∧ merged p r ≤ min (3/4) (p+r) := by
  sorry


end NNISPRGap
