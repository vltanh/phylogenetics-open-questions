import SequenceRejection.Defs

namespace SequenceRejectionChallenge

open SequenceRejection
open scoped ENNReal

theorem strongest_component_eq_stream (clearZeros : Bool) (scores : List (Option ℚ)) :
    maxComponentLoss clearZeros scores = rowSeverity scores := by
  sorry

theorem shortest_max_loss_is_component (clearZeros : Bool) (scores : List (Option ℚ))
    (a b : ℕ) (hSpan : validSpan scores a b = true)
    (hPositive : 0 < spanLoss scores a b)
    (hMax : spanLoss scores a b = rowSeverity scores)
    (hShortest : ∀ a' b', validSpan scores a' b' = true →
      spanLoss scores a' b' = rowSeverity scores → b - a ≤ b' - a') :
    component (bothMasks clearZeros scores) a b = true := by
  sorry

theorem absorption_tail_exact {d : ℕ} (initial : Fin d → ℚ) (kernels : List (Kernel d))
    (hModel : validModel initial kernels) (H : ℕ) (hH : 0 < H) :
    absorptionTail initial kernels H = bruteTail initial kernels H := by
  sorry

theorem smallest_calibrated_cutoff {d : ℕ} (initial : Fin d → ℚ)
    (kernels : List (Kernel d)) (hModel : validModel initial kernels) (α : ℚ) (hα : 0 ≤ α) :
    let cutoff := selectedCutoff initial kernels α
    0 < cutoff ∧ bruteTail initial kernels cutoff ≤ α ∧
      ∀ H, 0 < H → H < cutoff → α < bruteTail initial kernels H := by
  sorry

theorem finite_context_mixture_bound {contexts : ℕ} (mass nullTail : Fin contexts → ℚ) (α : ℚ)
    (hMass : ∀ i, 0 ≤ mass i) (hTotal : ∑ i, mass i = 1)
    (hBound : ∀ i, nullTail i ≤ α) :
    ∑ i, mass i * nullTail i ≤ α := by
  sorry

open MeasureTheory in
theorem database_false_exclusion {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {rows : ℕ} (drop : Fin rows → Set Ω)
    («protected» : Finset (Fin rows)) (budget : Fin rows → ℝ≥0∞)
    (hBound : ∀ i ∈ «protected», μ (drop i) ≤ budget i) :
    μ (⋃ i ∈ «protected», drop i) ≤ ∑ i ∈ «protected», budget i := by
  sorry

end SequenceRejectionChallenge
