module

public import SignedInversions.Main

@[expose] public section

open scoped BigOperators

namespace SignedInversionsChallenge

/-- Theorem 1, deterministic update of a signed tag. -/
theorem signed_tag_projection {n : ℕ} (word : Word n) (cut : Cuts n) (label : Fin n) :
    let next := moveTag cut (findLabel word label)
    relocateWord word cut next.1 = (label, next.2) := by
  exact SignedInversionsResults.signed_tag_projection word cut label

/-- Theorem 1, unique switching interval for a different absolute successor. -/
theorem absolute_successor_switch_count {n : ℕ} (word : Word n)
    (first other : Fin n) (hFirst : first.val = 0) (hOther : other ≠ word.1 first) :
    ((events n).filter (fun cut => (relocateWord word cut first).1 = other)).card = 1 := by
  exact SignedInversionsResults.absolute_successor_switch_count word first other hFirst hOther

/-- Equation (1), averaged signed successor rates. -/
theorem stationary_two_rate_projection {n : ℕ} (first : Fin n) (hFirst : first.val = 0)
    (initial outcome : Location n) (distinct : initial ≠ outcome) :
    stationaryRate first initial outcome =
      if initial.1 = outcome.1 then switchRate n else switchRate n / 2 := by
  exact SignedInversionsResults.stationary_two_rate_projection first hFirst initial outcome distinct

/-- Section 3, interval reflection count at two positions. -/
theorem reflected_interval_count {n : ℕ} (i j : Fin n) :
    reflectionCount i j = min (depth i) (depth j) := by
  exact SignedInversionsResults.reflected_interval_count i j

/-- Lemma 2, decomposition into nested indicator outer products. -/
theorem nested_interval_matrix_positive {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, wMatrix i j * x i * x j) =
      ∑ h : Fin n, (∑ i, if h.val + 1 ≤ depth i then x i else 0) ^ 2 := by
  exact SignedInversionsResults.nested_interval_matrix_positive x

/-- Equation (2), action on sign-odd functions. -/
theorem signed_position_generator_formula {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    oddReversalGenerator f i =
      -switchRate n * ((∑ j, wMatrix i j * f j) + (coveringCount i : ℝ) * f i) := by
  exact SignedInversionsResults.signed_position_generator_formula f i

/-- Theorem 3, optimal equal-input row loss. -/
theorem best_equal_input_row (m : ℕ) (hm : 0 < m) (d : ℝ) (hd : 0 ≤ d) :
    IsLeast { loss | ∃ y, rowLoss m d y = loss } ((m : ℝ) * d / (m + 1 : ℝ)) := by
  exact SignedInversionsResults.best_equal_input_row m hm d hd

/-- Theorem 3, exact total variation distances for the specified eigenvalues. -/
theorem pair_row_tv_errors {n : ℕ} (hn : 2 ≤ n) (x : Location n)
    (even odd fixedOdd : ℝ) (hOrdered : 0 ≤ fixedOdd ∧ fixedOdd ≤ odd ∧ odd ≤ even ∧ even ≤ 1) :
    tv (twoRate even odd x) (twoRate even fixedOdd x) = (odd - fixedOdd) / 2 ∧
      IsLeast { loss | ∃ off, 0 ≤ off ∧ off ≤ 1 / (2 * (n : ℝ)) ∧
        tv (twoRate even odd x) (equalInput off x) = loss }
        (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) * (even - odd)) := by
  exact SignedInversionsResults.pair_row_tv_errors hn x even odd fixedOdd hOrdered

/-- Theorem 3, unique crossover under the spectral moment assumptions. -/
theorem unique_positive_crossover {k : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (weights offsets : Fin k → ℝ) (hWeight : ∀ j, 0 < weights j)
    (hOffset : ∀ j, 1 ≤ offsets j) (hHalf : (∑ j, weights j) = 1/2)
    (hDerivative : (∑ j, weights j * offsets j) = 1) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ crossover n weights offsets u = 0 := by
  exact SignedInversionsResults.unique_positive_crossover n hn weights offsets hWeight hOffset hHalf hDerivative

/-- Section 4, attenuation of sign-odd contrasts. -/
theorem odd_contrast_attenuates {n : ℕ} (even odd : ℝ) (x : Location n) (f : Fin n → ℝ) :
    (∑ y, twoRate even odd x y * (orientationSign y.2 * f y.1)) =
      odd * orientationSign x.2 * f x.1 := by
  exact SignedInversionsResults.odd_contrast_attenuates even odd x f

/-- Theorem 4, within-side and across-side moment contrast. -/
theorem quartet_same_minus_cross {n : ℕ} (hn : 0 < n) (even odd : ℝ)
    (f : Fin n → ℝ) (hCentered : (∑ i, f i) = 0) (pendantProduct : ℝ) :
    pendantProduct *
      (pairing even odd (fun x => f x.1 ^ 2) (fun _ => 1) -
        pairing even odd (fun x => f x.1) (fun x => f x.1)) =
      pendantProduct * squareMean f * (1 - even) := by
  exact SignedInversionsResults.quartet_same_minus_cross hn even odd f hCentered pendantProduct

/-- Theorem 4, expectation perturbation from total variation. -/
theorem linear_quartet_perturbation {X : Type} [Fintype X] (p q : X → ℝ)
    (contrast : X → ℝ) (hContrast : ∀ x, |contrast x| ≤ 2) :
    |(∑ x, p x * contrast x) - ∑ x, q x * contrast x| ≤ 4 * tv p q := by
  exact SignedInversionsResults.linear_quartet_perturbation p q contrast hContrast

/-- Equation (6), multiple-event Poisson probability bound. -/
theorem poisson_multiple_event_bound (total : ℝ) (hTotal : 0 ≤ total) :
    1 - Real.exp (-total) * (1 + total) ≤ total ^ 2 / 2 := by
  exact SignedInversionsResults.poisson_multiple_event_bound total hTotal

/-- Theorem 4, strict separation under the contrast error. -/
theorem short_tree_contrast_selects_correct_split (idealWrong certifiedError : ℝ)
    (trueCorrect trueWrong : ℝ) (hCorrect : |trueCorrect| ≤ certifiedError)
    (hWrong : |trueWrong - idealWrong| ≤ certifiedError)
    (hSeparation : 2 * certifiedError < |idealWrong|) :
    |trueCorrect| < |trueWrong| := by
  exact SignedInversionsResults.short_tree_contrast_selects_correct_split idealWrong certifiedError trueCorrect trueWrong hCorrect hWrong hSeparation

end SignedInversionsChallenge
