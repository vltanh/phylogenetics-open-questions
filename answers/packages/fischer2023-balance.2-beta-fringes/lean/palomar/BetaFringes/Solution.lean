module

public import BetaFringes.Main

public noncomputable section

namespace BetaFringesChallenge

open BetaFringes

/-- Complete clades of a fixed size use disjoint leaves. -/
theorem clade_count_bound (k : ℕ) (t : Tree) : k * mCount k t ≤ leaves t := by
  exact BetaFringes.clade_count_bound k t

/-- Balanced four-leaf clades are included among the four-leaf clades. -/
theorem balanced_count_bound (t : Tree) : balancedFour t ≤ mCount 4 t := by
  exact BetaFringes.balanced_count_bound t

/-- The probability of the balanced four-leaf tree under Aldous beta splitting. -/
theorem splitFour (b : ℝ) (hb : -2 < b) : qBeta b 4 2 = p b := by
  exact BetaFringes.splitFour b hb

/-- The balanced-quartet probability lies in the estimator's inversion domain. -/
theorem probability_and_inverse (b : ℝ) (hb : -2 < b) :
    0 < p b ∧ p b < 3 / 7 ∧ invP (p b) = b := by
  exact BetaFringes.probability_and_inverse b hb

/-- The split probabilities are positive and have total mass one at each size. -/
theorem proper_beta (b : ℝ) (hb : -2 < b) : proper (qBeta b) := by
  exact BetaFringes.proper_beta b hb

/-- Averaging conditional coverage bounds with the law of the trial count preserves coverage. -/
theorem coverage_average (sizes : Finset ℕ) (mass coverage : ℕ → ℝ) (c : ℝ)
    (hm : ∀ m ∈ sizes, 0 ≤ mass m) (ht : ∑ m ∈ sizes, mass m = 1)
    (hc : ∀ m ∈ sizes, c ≤ coverage m) :
    c ≤ ∑ m ∈ sizes, mass m * coverage m := by
  exact BetaFringes.coverage_average sizes mass coverage c hm ht hc

end BetaFringesChallenge
