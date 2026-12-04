import JointGall.Model

open scoped BigOperators

namespace JointGallDraft

theorem first_exit_recurrence {X : Type*} [DecidableEq X]
    (factor : X → Finset X → ℝ) (best : Finset X → ℝ)
    (nonnegative : ∀ a S, 0 ≤ factor a S)
    (opt : ∀ S, optimal factor S (best S))
    (S : Finset X) (nonempty : S.Nonempty) :
    (∀ a ∈ S, factor a (S.erase a) * best (S.erase a) ≤ best S) ∧
      ∃ a ∈ S, best S = factor a (S.erase a) * best (S.erase a) := by
  sorry

theorem complementary_arm_optimum {X : Type*} [DecidableEq X]
    (f₀ f₁ : X → Finset X → ℝ) (A₀ A₁ cross : Finset X → ℝ)
    (positive₀ : ∀ a S, 0 ≤ f₀ a S) (positive₁ : ∀ a S, 0 ≤ f₁ a S)
    (positiveCross : ∀ S, 0 ≤ cross S)
    (opt₀ : ∀ S, optimal f₀ S (A₀ S)) (opt₁ : ∀ S, optimal f₁ S (A₁ S))
    (all split : Finset X) (contained : split ⊆ all)
    (optSplit : ∀ S ⊆ all, cross S * A₀ S * A₁ (all \ S) ≤
      cross split * A₀ split * A₁ (all \ split)) :
    ∃ left right : List X, realizes split left ∧ realizes (all \ split) right ∧
      cross split * chainValue f₀ left * chainValue f₁ right =
        cross split * A₀ split * A₁ (all \ split) ∧
      ∀ S ⊆ all, ∀ l r, realizes S l → realizes (all \ S) r →
        cross S * chainValue f₀ l * chainValue f₁ r ≤
          cross split * chainValue f₀ left * chainValue f₁ right := by
  sorry

theorem finite_probability_upper_envelope
    (m₀ m₁ : Bool) (gamma t₀ t₁ eta : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta) :
    geneProbability m₀ m₁ gamma t₀ t₁ ≤
      saturatedProbability m₀ m₁ gamma + eta * (1 - saturatedProbability m₀ m₁ gamma)/3 := by
  sorry

theorem score_product_upper {I : Type*} [Fintype I]
    (exact upper : I → ℝ) (c : I → ℕ)
    (nonneg : ∀ i, 0 ≤ exact i) (bound : ∀ i, exact i ≤ upper i) :
    (∏ i, exact i ^ c i) ≤ ∏ i, upper i ^ c i := by
  sorry

theorem finite_smoothed_log_gap
    (m₀ m₁ : Bool) (gamma t₀ t₁ eta epsilon : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta)
    (tail : eta ≤ 1) (smoothing : epsilon ∈ Set.Ioc (0:ℝ) 1) :
    |Real.log (smooth epsilon (geneProbability m₀ m₁ gamma t₀ t₁)) -
      Real.log (smooth epsilon (saturatedProbability m₀ m₁ gamma))| ≤
        2*(1-epsilon)*eta/epsilon := by
  sorry

theorem total_smoothed_log_gap {I : Type*} [Fintype I]
    (c finite limiting : I → ℝ) (D : ℝ)
    (counts : ∀ i, 0 ≤ c i)
    (uniform : ∀ i, |Real.log (finite i) - Real.log (limiting i)| ≤ D) :
    |logScore c finite - logScore c limiting| ≤ (∑ i, c i) * D := by
  sorry

theorem finite_grid_regret (bestFinite chosenFinite bestLimit gridLimit error gridError : ℝ)
    (upper : bestFinite ≤ bestLimit + error)
    (grid : bestLimit ≤ gridLimit + gridError)
    (lower : gridLimit - error ≤ chosenFinite) :
    bestFinite - chosenFinite ≤ 2*error + gridError := by
  sorry

theorem fixed_backbone_witness_ratio :
    (((1:ℚ)/30)^7 * ((29:ℚ)/60)^23 * ((14:ℚ)/15)^2) /
      (((1:ℚ)/30)^9 * ((29:ℚ)/60)^18 * ((14:ℚ)/15)^5) =
        (20511149:ℚ)/702464 := by
  sorry

end JointGallDraft
