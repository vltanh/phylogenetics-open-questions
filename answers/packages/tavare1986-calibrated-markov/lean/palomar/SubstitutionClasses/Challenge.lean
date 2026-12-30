module

public import SubstitutionClasses.Defs

@[expose] public section

namespace SubstitutionClassesChallenge

open SubstitutionClasses

theorem classes_partition (w : Base → Base → ℝ) :
    classMass w .transition + classMass w .transversion = offDiagonal w := by
  sorry

theorem classes_normalize (w : Base → Base → ℝ) (h : offDiagonal w ≠ 0) :
    amongChanges w .transition + amongChanges w .transversion = 1 := by
  sorry

theorem flux_nonnegative (π : Base → ℝ) (Q : Base → Base → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) :
    0 ≤ classMass (flux π Q) .transition ∧ 0 ≤ classMass (flux π Q) .transversion := by
  sorry

theorem amongChanges_scaled (a : ℝ) (ha : a ≠ 0) (w : Base → Base → ℝ) (c : Change) :
    amongChanges (scaled a w) c = amongChanges w c := by
  sorry

theorem event_probabilities (π : Base → ℝ) (Q : Base → Base → ℝ) {duration : ℝ}
    (h : 0 < duration) :
    amongChanges (scaled duration (flux π Q)) .transition = amongChanges (flux π Q) .transition ∧
    amongChanges (scaled duration (flux π Q)) .transversion = amongChanges (flux π Q) .transversion := by
  sorry

theorem reversible_pair (π : Base → ℝ) (P : Base → Base → ℝ) (h : detailedBalance π P) :
    pairTable π P = flux π (twoSteps P) := by
  sorry

theorem path_scale (t c : ℝ) (h : c ≠ 0) (Q : Base → Base → ℝ) :
    pathArgument (t / c) (scaled c Q) = pathArgument t Q := by
  sorry

theorem kimura_example_at_log_time :
    let duration := Real.log 2 / 4
    amongChanges (flux uniform (kimuraRates 3 1)) .transition = 3 / 5 ∧
    amongChanges (flux uniform (kimuraKernel (Real.exp (-4 * duration)) (Real.exp (-8 * duration))))
      .transition = 1 / 2 := by
  sorry

end SubstitutionClassesChallenge
