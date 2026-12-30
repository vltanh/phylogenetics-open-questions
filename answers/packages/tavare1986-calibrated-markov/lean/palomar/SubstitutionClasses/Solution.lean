module

public import SubstitutionClasses.Probabilities

@[expose] public section

namespace SubstitutionClassesChallenge

open SubstitutionClasses

theorem classes_partition (w : Base → Base → ℝ) :
    classMass w .transition + classMass w .transversion = offDiagonal w :=
  SubstitutionClasses.classes_partition w

theorem classes_normalize (w : Base → Base → ℝ) (h : offDiagonal w ≠ 0) :
    amongChanges w .transition + amongChanges w .transversion = 1 :=
  SubstitutionClasses.classes_normalize w h

theorem flux_nonnegative (π : Base → ℝ) (Q : Base → Base → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) :
    0 ≤ classMass (flux π Q) .transition ∧ 0 ≤ classMass (flux π Q) .transversion :=
  SubstitutionClasses.flux_nonnegative π Q hπ hQ

theorem amongChanges_scaled (a : ℝ) (ha : a ≠ 0) (w : Base → Base → ℝ) (c : Change) :
    amongChanges (scaled a w) c = amongChanges w c :=
  SubstitutionClasses.amongChanges_scaled a ha w c

theorem event_probabilities (π : Base → ℝ) (Q : Base → Base → ℝ) {duration : ℝ}
    (h : 0 < duration) :
    amongChanges (scaled duration (flux π Q)) .transition = amongChanges (flux π Q) .transition ∧
    amongChanges (scaled duration (flux π Q)) .transversion = amongChanges (flux π Q) .transversion :=
  SubstitutionClasses.event_probabilities π Q h

theorem reversible_pair (π : Base → ℝ) (P : Base → Base → ℝ) (h : detailedBalance π P) :
    pairTable π P = flux π (twoSteps P) :=
  SubstitutionClasses.reversible_pair π P h

theorem path_scale (t c : ℝ) (h : c ≠ 0) (Q : Base → Base → ℝ) :
    pathArgument (t / c) (scaled c Q) = pathArgument t Q :=
  SubstitutionClasses.path_scale t c h Q

theorem kimura_example_at_log_time :
    let duration := Real.log 2 / 4
    amongChanges (flux uniform (kimuraRates 3 1)) .transition = 3 / 5 ∧
    amongChanges (flux uniform (kimuraKernel (Real.exp (-4 * duration)) (Real.exp (-8 * duration))))
      .transition = 1 / 2 :=
  SubstitutionClasses.kimura_example_at_log_time

end SubstitutionClassesChallenge
