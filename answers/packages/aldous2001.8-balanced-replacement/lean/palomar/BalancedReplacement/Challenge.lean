import BalancedReplacement.Core

namespace BalancedReplacement

noncomputable section

open scoped BigOperators

/-- Theorem 1, marked cladogram law conditional on the eligible replacement schedule. -/
theorem scheduled_shape (n : ℕ) (events : List Replacement) (hn : 2 ≤ n)
    (feasibleEvents : feasible n 1 events) (nonempty : 0 < scheduledCount events) :
    scheduledShapeMass n events = yuleShapeMass (scheduledCount events) := by
  sorry

/-- Theorem 2 proof, one-founder hitting probability. -/
theorem constant_fixation_formula (n : ℕ) (p : ℝ) (hn : 2 ≤ n) (hp : 0 < p) (hp₁ : p < 1) :
    fixFromOne n (fun _ => p) = constantFixation n p := by
  sorry

/-- Theorem 2 proof, exact conditional tail with counted down steps. -/
theorem tail_formula (n d : ℕ) (r : ℝ) (hn : 2 ≤ n) (hr : 0 < r) :
    (∑' path : List ℕ,
      if (downwardVector n path).sum ≤ d then conditionalPathMass n (fun _ => fitnessUp r) path else 0) =
      fitnessTail n r d := by
  sorry

/-- Theorem 2, stochastic ordering on the favored-fitness range. -/
theorem tail_strict (n d : ℕ) (r₁ r₂ : ℝ) (hn : 3 ≤ n) (h₁ : 1 ≤ r₁) (h₂ : r₁ < r₂) :
    fitnessTail n r₁ d < fitnessTail n r₂ d := by
  sorry

/-- Theorem 2, the lower-tail threshold controls size under the composite null. -/
theorem valid_lower_tail_test (n d : ℕ) (r r₀ α : ℝ) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hNull : r ≤ r₀) (hCritical : fitnessTail n r₀ d ≤ α) :
    fitnessTail n r d ≤ α := by
  sorry

/-- Theorem 2, exact reciprocal-fitness symmetry. -/
theorem tail_reciprocal (n d : ℕ) (r : ℝ) (hn : 2 ≤ n) (hr : 0 < r) :
    fitnessTail n r d = fitnessTail n (1 / r) d := by
  sorry

/-- Theorem 2, explicit neutral test without marked losses. -/
theorem neutral_zero_down (n : ℕ) (hn : 2 ≤ n) :
    fitnessTail n 1 0 = (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
  sorry

/-- Theorem 2, fixation with two species has zero downward jumps. -/
theorem two_tip_case (r : ℝ) (hr : 0 < r) :
    fitnessTail 2 r 0 = 1 := by
  sorry

/-- Theorem 3, entire successful jump path identifies the adjacent products. -/
theorem conditioned_path_equivalence (n : ℕ) (p q : ℕ → ℝ) (hn : 2 ≤ n)
    (hp : upValid n p) (hq : upValid n q) :
    conditionalPathMass n p = conditionalPathMass n q ↔
      ∀ j, 1 ≤ j → j + 1 < n → adjacentProduct p j = adjacentProduct q j := by
  sorry

/-- Theorem 3, the downward crossing vector has the same identification. -/
theorem conditioned_vector_equivalence (n : ℕ) (p q : ℕ → ℝ) (hn : 2 ≤ n)
    (hp : upValid n p) (hq : upValid n q) :
    conditionalVectorMass n p = conditionalVectorMass n q ↔
      ∀ j, 1 ≤ j → j + 1 < n → adjacentProduct p j = adjacentProduct q j := by
  sorry

/-- Theorem 4, the affine transform favors marked expansion and preserves the neutral adjacent products. -/
theorem positive_tilt (n k : ℕ) (c : ℝ) (hc : 0 < c) (hk : 0 < k) (hkn : k < n) :
    (1 / 2 : ℝ) < tiltedUp c k ∧ tiltedUp c k < 1 ∧
    (k + 1 < n → adjacentProduct (tiltedUp c) k = 1 / 4) := by
  sorry

/-- Theorem 4, the overall replacement hazard is unchanged. -/
theorem balanced_hazard (n k : ℕ) (β c : ℝ) (hc : 0 < c) (hk : 0 < k) (hkn : k < n) :
    tiltedHazard n k β c = neutralHazard n β := by
  sorry

/-- Theorem 4, distinct successful fixation probability. -/
theorem success_probability (n : ℕ) (c : ℝ) (hn : 2 ≤ n) (hc : 0 < c) :
    fixFromOne n (tiltedUp c) = h c n / ((n : ℝ) * h c 1) ∧
      1 / (n : ℝ) < fixFromOne n (tiltedUp c) := by
  sorry

/-- Theorem 4, likelihood ratio for timed ordered-pair records stopping at fixation. -/
theorem timed_density_ratio (n : ℕ) (β c : ℝ) (events : List TimedEvent)
    (hn : 2 ≤ n) (hβ : 0 < β) (hc : 0 < c) (valid : connectedTiming n (initialTypes n) events) :
    tiltedDensity n β c events = (h c n / h c 1) * neutralDensity n β events := by
  sorry

/-- Theorem 4, equality after normalizing on successful fixation. -/
theorem timed_conditional_equality (n : ℕ) (β c : ℝ) (events : List TimedEvent)
    (hn : 2 ≤ n) (hβ : 0 < β) (hc : 0 < c) (valid : connectedTiming n (initialTypes n) events) :
    tiltedDensity n β c events / fixFromOne n (tiltedUp c) =
      neutralDensity n β events / fixFromOne n (fun _ => 1 / 2) := by
  sorry

end

end BalancedReplacement
