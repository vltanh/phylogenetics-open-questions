import DiagonalOdds.Defs

open DiagonalOdds
open scoped BigOperators

namespace DiagonalOddsChallenge

theorem smoothed_model_is_valid {A : Type*} [Fintype A] (Q₀ : Model A) (valid₀ : Q₀.Valid)
    (C₀ : A → ℝ) (C : A → A → ℝ) (nonneg₀ : ∀ a, 0 ≤ C₀ a)
    (nonneg : ∀ a b, 0 ≤ C a b) (η : ℝ) (positive : 0 < η) :
    (fittedModel Q₀ C₀ C η).Valid := by
  sorry

theorem normalized_segment_score {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (a : A) (word : List A) :
    Real.log (odds Q₀ Q₁ (a :: word)) = boundaryScore Q₀ Q₁ a + tailScore Q₀ Q₁ a word := by
  sorry

theorem prefix_ratio_martingale {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (a : A) (word : List A) :
    (∑ b, Q₀.transition a b * odds Q₀ Q₁ (word ++ [a, b])) =
      odds Q₀ Q₁ (word ++ [a]) := by
  sorry

theorem finite_prefix_bound {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (H : ℕ) (u : ℝ) (positive : 0 < u) :
    prefixMass Q₀ Q₁ H u ≤ 1 / u := by
  sorry

theorem all_starts_all_lengths {A B : Type*} [Fintype A] [Fintype B]
    (X : Model A) (Y : Model B) (Q₁ : Model (A × B))
    (validX : X.Valid) (validY : Y.Valid) (valid₁ : Q₁.Valid)
    (stationaryX : X.Stationary) (stationaryY : Y.Stationary) (m n : ℕ)
    (positiveM : 0 < m) (positiveN : 0 < n) (α : ℝ) (level : α ∈ Set.Ioo (0 : ℝ) 1) :
    scanMass X Y Q₁ m n ((m : ℝ) * n / α) ≤ α := by
  sorry

theorem grid_chain_optimum {A B : Type*} [Fintype A] [Fintype B] [Inhabited A] [Inhabited B]
    (Q₀ Q₁ : Model (A × B)) (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid)
    (x : List A) (y : List B) (penalty : ℝ) (cost : 0 ≤ penalty) :
    let best := (grid (gridBoundary Q₀ Q₁ x y penalty) (gridStep Q₀ Q₁ x y) x.length y.length).1
    (∃ chain, chainValid chain x.length y.length ∧ chainScore Q₀ Q₁ x y penalty chain = best) ∧
    ∀ chain, chainValid chain x.length y.length → chainScore Q₀ Q₁ x y penalty chain ≤ best := by
  sorry

theorem expected_adjacent_gain {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (stationary : Q₁.Stationary) (l : ℕ) :
    logMean Q₁ Q₀ Q₁ l - logMean Q₁ Q₀ (iid Q₁.initial) l =
      ((l - 1 : ℕ) : ℝ) * adjacentInformation Q₁ := by
  sorry

theorem adjacent_information_zero {A : Type*} [Fintype A] (Q₁ : Model A) (valid₁ : Q₁.Valid) :
    0 ≤ adjacentInformation Q₁ ∧
    (adjacentInformation Q₁ = 0 ↔ ∀ a b, Q₁.transition a b = Q₁.initial b) := by
  sorry

theorem best_normalized_column_score {A : Type*} [Fintype A]
    (v q s : A → ℝ) (posV : ∀ a, 0 < v a) (posQ : ∀ a, 0 < q a)
    (sumV : ∑ a, v a = 1) (sumQ : ∑ a, q a = 1)
    (norm : ∑ a, q a * Real.exp (s a) ≤ 1) :
    (∑ a, v a * s a) ≤ relativeEntropy v q ∧
      (∑ a, q a * Real.exp (Real.log (v a / q a))) = 1 ∧
      (∑ a, v a * Real.log (v a / q a)) = relativeEntropy v q := by
  sorry

theorem equal_counts_different_odds :
    let a : BinaryPair := (0, 0)
    let b : BinaryPair := (0, 1)
    odds uniformBinaryRows parityAlternative [a, a, b, b] = 9 / 8 ∧
    odds uniformBinaryRows parityAlternative [a, b, a, b] = 1 / 8 := by
  sorry

end DiagonalOddsChallenge
