import DiscreteBootstrap.Main

noncomputable section
open scoped BigOperators

namespace DiscreteBootstrapChallenge
open DiscreteBootstrap

/-- Theorem 1: coefficient equals independent count-vector law. -/
theorem coeff2_rivals_eq_enumeration (j : ℕ) (q : List ℝ) (s h : ℕ) :
    coeff2 (rivals j q) s h = enumeration j q s h := by
  exact DiscreteBootstrap.coeff2_rivals_eq_enumeration j q s h

/-- Theorem 1: coefficient recurrence computes the product. -/
theorem dynamic_eq_coeff2 (j : ℕ) (q : List ℝ) (s h : ℕ) :
    dynamic j q s h = coeff2 (rivals j q) s h := by
  exact DiscreteBootstrap.dynamic_eq_coeff2 j q s h

/-- Theorem 1: exact response computation. -/
theorem algorithm_exact (m : ℕ) (p : ℝ) (q : List ℝ) :
    algorithm m p q = response m p q := by
  exact DiscreteBootstrap.algorithm_exact m p q

/-- Proposition 2: candidate-transition inequality. -/
theorem cubic_transition_bound (r M : ℕ) : transitionBound r M ≤ 2 * r * M ^ 3 := by
  exact DiscreteBootstrap.cubic_transition_bound r M

/-- Theorem 3: first response. -/
theorem response_one (p : ℝ) (q : List ℝ) : response 1 p q = p := by
  exact DiscreteBootstrap.response_one p q

/-- Theorem 3: second response. -/
theorem response_two (p : ℝ) (q : List ℝ) (hnorm : p + powerSum 1 q = 1) :
    response 2 p q = p := by
  exact DiscreteBootstrap.response_two p q hnorm

/-- Theorem 3: third response. -/
theorem response_three (p : ℝ) (q : List ℝ) (hnorm : p + powerSum 1 q = 1) :
    response 3 p q = moment3 p (powerSum 2 q) := by
  exact DiscreteBootstrap.response_three p q hnorm

/-- Theorem 3: fourth response. -/
theorem response_four (p : ℝ) (q : List ℝ) (hnorm : p + powerSum 1 q = 1) :
    response 4 p q = moment4 p (powerSum 2 q) (powerSum 3 q) := by
  exact DiscreteBootstrap.response_four p q hnorm

/-- Corollary 4: square sum recovery. -/
theorem recover_square_sum (p : ℝ) (q : List ℝ)
    (hp : p ≠ 0) (hnorm : p + powerSum 1 q = 1) :
    powerSum 2 q = 1 + p - p ^ 2 - response 3 p q / p := by
  exact DiscreteBootstrap.recover_square_sum p q hp hnorm

/-- Corollary 4: cube sum recovery. -/
theorem recover_cube_sum (p : ℝ) (q : List ℝ)
    (hp : p ≠ 0) (hnorm : p + powerSum 1 q = 1) :
    powerSum 3 q = (response 4 p q - p - 3 * p ^ 2 + 5 * p ^ 3 -
      2 * p ^ 4 + 3 * p * powerSum 2 q) / (2 * p) := by
  exact DiscreteBootstrap.recover_cube_sum p q hp hnorm

/-- Corollary 4: actual count under equal rivals. -/
theorem recover_equal_rival_count (n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    (n : ℝ) = p * (1 - p) ^ 2 /
      (p * (1 + p - p ^ 2) - response 3 p (List.replicate n ((1 - p) / n))) := by
  exact DiscreteBootstrap.recover_equal_rival_count n hn p hp hp1

/-- Corollary 4: effective count for unequal rivals. -/
theorem recover_effective_rival_count (p : ℝ) (q : List ℝ)
    (hp : p ≠ 0) (hnorm : p + powerSum 1 q = 1) :
    p * (1 - p) ^ 2 / (p * (1 + p - p ^ 2) - response 3 p q) =
      (1 - p) ^ 2 / powerSum 2 q := by
  exact DiscreteBootstrap.recover_effective_rival_count p q hp hnorm

/-- Corollary 4: effective count upper bound. -/
theorem effective_count_upper (p : ℝ) (q : List ℝ)
    (hnorm : p + powerSum 1 q = 1) (h2 : 0 < powerSum 2 q) :
    (1 - p) ^ 2 / powerSum 2 q ≤ (q.length : ℝ) := by
  exact DiscreteBootstrap.effective_count_upper p q hnorm h2

/-- Proposition 5: normalized examples. -/
theorem collision_normalized :
    (1 / 2 : ℝ) + powerSum 1 collisionA = 1 ∧
    (1 / 2 : ℝ) + powerSum 1 collisionB = 1 := by
  exact DiscreteBootstrap.collision_normalized

/-- Proposition 5: strictly positive examples. -/
theorem collision_positive :
    (∀ x ∈ collisionA, 0 < x) ∧ (∀ x ∈ collisionB, 0 < x) := by
  exact DiscreteBootstrap.collision_positive

/-- Proposition 5: equal first three responses. -/
theorem collision_first_three :
    response 1 (1 / 2) collisionA = response 1 (1 / 2) collisionB ∧
    response 2 (1 / 2) collisionA = response 2 (1 / 2) collisionB ∧
    response 3 (1 / 2) collisionA = response 3 (1 / 2) collisionB ∧
    response 3 (1 / 2) collisionA = 37 / 64 := by
  exact DiscreteBootstrap.collision_first_three

/-- Proposition 5: unequal fourth responses. -/
theorem collision_fourth_gap :
    response 4 (1 / 2) collisionB - response 4 (1 / 2) collisionA = 1 / 1152 := by
  exact DiscreteBootstrap.collision_fourth_gap

/-- Proposition 5: no universal first/third predictor. -/
theorem no_universal_two_scale_predictor :
    ¬ ∃ f : ℝ → ℝ → ℝ,
      ∀ (p : ℝ) (q : List ℝ),
        0 < p → (∀ x ∈ q, 0 < x) → p + powerSum 1 q = 1 →
        f (response 1 p q) (response 3 p q) = response 4 p q := by
  exact DiscreteBootstrap.no_universal_two_scale_predictor

end DiscreteBootstrapChallenge
