import LocationMetric.Core

open scoped BigOperators ENNReal NNReal

open LocationMetric

namespace LocationMetricChallenge

variable {α : Type} [DecidableEq α]

theorem spacing_metric (prices : Prices α) (spacing : Spacing)
    (hprice : PriceMetric prices) (hmono : Monotone spacing)
    (hcancel : ShiftedSubadditive spacing ∨ UniformIndels prices) :
    IsFiniteMetric (distance prices spacing) := by
  exact LocationMetric.spacing_metric prices spacing hprice hmono hcancel

theorem geometric_spacing {k : ℕ} (w p : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin k, w i) = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    Monotone (geometricSpacing w p) ∧
      ((∀ i, p i ≤ 1 / 2) → ShiftedSubadditive (geometricSpacing w p)) := by
  exact LocationMetric.geometric_spacing w p hw hsum hp

theorem location_example :
    distance unitPrice (fun r => 2 + r) [false, false] [true, false] = 3 ∧
    distance unitPrice (fun r => 2 + r) [false, false] [false, true] = 4 ∧
    distance unitPrice nonmonotoneSpacing [] [false, false] = 6 ∧
    distance unitPrice nonmonotoneSpacing [] [false] = 3 ∧
    distance unitPrice nonmonotoneSpacing [false] [false, false] = 1 := by
  exact LocationMetric.location_example

theorem edit_recurrence (prices : Prices α) (spacing : Spacing)
    (x y : List α) (i j : ℕ) (hi : i ≤ x.length) (hj : j ≤ y.length)
    (hstart : (i, j) ≠ (0, 0)) :
    editEnding prices spacing x y i j =
      sInf {weight | ∃ (p q r : ℕ) (a b : Option α),
        EditEdge x y p q i j a b ∧ MatchingSuffix x y p q r ∧
        weight = (prices a b : ℝ≥0∞) +
          editEnding prices spacing x y (p - r) (q - r) + (spacing r : ℝ≥0∞)} := by
  exact LocationMetric.edit_recurrence prices spacing x y i j hi hj hstart

theorem terminal_recurrence (prices : Prices α) (spacing : Spacing) (x y : List α) :
    distance prices spacing x y =
      sInf {weight | ∃ r : ℕ, MatchingSuffix x y x.length y.length r ∧
        weight = editEnding prices spacing x y (x.length - r) (y.length - r)} := by
  exact LocationMetric.terminal_recurrence prices spacing x y

theorem suffix_update (prices : Prices α) (spacing : Spacing) (x y : List α)
    (slope : ℝ≥0) (i j : ℕ) (hi : i + 1 ≤ x.length) (hj : j + 1 ≤ y.length) :
    suffixMinimum prices spacing x y slope (i + 1) (j + 1) =
      if x[i]? = y[j]? then
        min (editEnding prices spacing x y (i + 1) (j + 1))
          (suffixMinimum prices spacing x y slope i j + (slope : ℝ≥0∞))
      else editEnding prices spacing x y (i + 1) (j + 1) := by
  exact LocationMetric.suffix_update prices spacing x y slope i j hi hj

theorem affine_inner_minimum (prices : Prices α) (x y : List α)
    (intercept slope : ℝ≥0) (i j : ℕ) :
    (sInf {weight : ℝ≥0∞ | ∃ r : ℕ, MatchingSuffix x y i j r ∧
      weight = editEnding prices (fun n => intercept + slope * n) x y (i - r) (j - r) +
        ((intercept + slope * r : ℝ≥0) : ℝ≥0∞)}) =
      (intercept : ℝ≥0∞) + suffixMinimum prices (fun n => intercept + slope * n) x y slope i j := by
  exact LocationMetric.affine_inner_minimum prices x y intercept slope i j

end LocationMetricChallenge
