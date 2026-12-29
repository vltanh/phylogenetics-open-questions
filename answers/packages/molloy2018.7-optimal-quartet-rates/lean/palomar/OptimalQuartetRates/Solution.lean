import OptimalQuartetRates.Defs

noncomputable section

open OptimalQuartetRates Filter
open scoped BigOperators Topology

namespace OptimalQuartetRatesChallenge

/-- Lemma 1, single-sign and paired-sign patterns derived from the even moments.
    The coalescent argument establishing those moments is in the manuscript. -/
theorem pattern_classes (u v w : ℝ) :
    2 * pattern u v w 1 1 (-1) (-1) = (1 + 2*u - 4*v + w) / 8 ∧
    2 * pattern u v w 1 (-1) 1 (-1) = (1 - 2*u + w) / 8 ∧
    2 * pattern u v w 1 (-1) (-1) 1 = (1 - 2*u + w) / 8 ∧
    pattern u v w (-1) 1 1 1 = (1 - w) / 16 := by
  sorry

/-- Equations (1)--(3), exact signal and fourth moment at the star. -/
theorem split_signal (r τ f : ℝ) :
    matching r τ f - rival r τ f =
      sister r τ * (1 - Real.exp (-r*f)) / 2 ∧
    fourth r τ 0 = 3 * Real.exp (-2*r*τ) / ((3+r)*(1+r)) := by
  sorry

/-- Theorem 2, the affinity for two hypotheses related by a transposition. -/
theorem swapped_affinity (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    affinity p q = 1 - p - q + 2 * Real.sqrt (p*q) := by
  sorry

/-- Theorem 2, rate derivatives at the conserved endpoint. -/
theorem conserved_slopes (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    HasDerivAt (fun r => rival r τ f) (Real.exp (-2*f) / 12) 0 ∧
    HasDerivAt (fun r => matching r τ f) (Real.exp (-2*f) / 12 + f/2) 0 := by
  sorry

/-- Theorem 3, the short-internal-edge exponent at a fixed positive rate. -/
theorem short_edge_limit (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ) :
    Tendsto (fun f => exponent r τ f / f^2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (coefficient τ r)) := by
  sorry

/-- Theorem 3, uniqueness of the short-edge rate via its strictly convex reciprocal. -/
theorem unique_short_edge_optimum (τ : ℝ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Set.Ioi 0) (rateDenominator τ) ∧
      ∃! r, Maximizes (coefficient τ) r := by
  sorry

/-- Theorem 3, the optimal rate decreases strictly with terminal calendar length. -/
theorem optima_decrease (τ₁ τ₂ r₁ r₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : Maximizes (coefficient τ₁) r₁)
    (h₂ : Maximizes (coefficient τ₂) r₂) :
    r₂ < r₁ := by
  sorry

/-- Theorem 3, any selection of finite-edge maximizers converges.
    The proof uses uniform short-edge convergence on compact rate intervals
    and the two uniform endpoint bounds. -/
theorem finite_edge_optima_converge (τ rStar : ℝ) (hτ : 0 < τ)
    (hstar : Maximizes (coefficient τ) rStar)
    (best : ℝ → ℝ)
    (hbest : ∀ f, 0 < f → Maximizes (fun r => exponent r τ f) (best f)) :
    Tendsto best (nhdsWithin 0 (Set.Ioi 0)) (nhds rStar) := by
  sorry

/-- Proposition 4, a normalized common-law component bounds the affinity.
    The common no-exclusive-coalescence event is represented by the pointwise bounds. -/
theorem common_component {α : Type*} (xs : Finset α) (p q shared : α → ℝ)
    (a : ℝ) (ha : 0 ≤ a)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hp : ∀ x ∈ xs, a * shared x ≤ p x)
    (hq : ∀ x ∈ xs, a * shared x ≤ q x) :
    a ≤ distributionAffinity xs p q := by
  sorry

/-- Proposition 4, uniform alphabet-mass lower bounds control the squared
    Hellinger distance. The minimum point-mass bound for linked loci is in TeX. -/
theorem quadratic_affinity {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (b : ℝ) (hb : 0 < b)
    (hnormP : (∑ x ∈ xs, p x) = 1) (hnormQ : (∑ x ∈ xs, q x) = 1)
    (hp : ∀ x ∈ xs, b ≤ p x) (hq : ∀ x ∈ xs, b ≤ q x) :
    1 - distributionAffinity xs p q ≤
      (∑ x ∈ xs, |p x - q x|) ^ 2 / (8 * b) := by
  sorry

/-- Proposition 4, lower bound for three choices with complete observations
    on the common event. Outside that event an early merger gives the split. -/
theorem exact_oracle_bound (f : ℝ) (m : ℕ) (pCorrect : Fin 3 → ℝ)
    (h : (∑ i : Fin 3, pCorrect i) ≤ 1) :
    (2/3) * Real.exp (-2*f*(m : ℝ)) ≤
      ((∑ i : Fin 3, (1 - pCorrect i)) / 3) * Real.exp (-2*f*(m : ℝ)) := by
  sorry

end OptimalQuartetRatesChallenge
