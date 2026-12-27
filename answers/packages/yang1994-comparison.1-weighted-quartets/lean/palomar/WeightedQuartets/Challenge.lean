import WeightedQuartets.Defs

open WeightedQuartets Filter
open scoped BigOperators Topology

namespace WeightedQuartetsChallenge

theorem split_factorization {k : ℕ} (c : RateClass k) (normalized : ∑ a, c.pi a = 1)
    (x : Site k) (s : Split) :
    let y := arranged x s
    pruning c x s = c.internal * star c x +
      (1 - c.internal) * joint c (y 0) (y 1) * joint c (y 2) (y 3) := by
  sorry

theorem site_log_representation {m k : ℕ} (μ : Mixture m k) (ok : μ.Valid) (x : Site k)
    (s : Split) :
    0 < likelihood μ x s ∧
    (0 < weight μ x ↔ supportedShape (shape x)) ∧
    Real.log (likelihood μ x s) = Real.log (base μ x) +
      weight μ x * (2 - (weightedLength x s : ℝ)) := by
  sorry

theorem alignment_rank_equivalence {n m k : ℕ} (X : Fin n → Site k)
    (μ : Fin n → Mixture m k) (ok : ∀ i, (μ i).Valid) (s t : Split) :
    (∑ i, weight (μ i) (X i) * (weightedLength (X i) s : ℝ)) ≤
        (∑ i, weight (μ i) (X i) * (weightedLength (X i) t : ℝ)) ↔
    (∑ i, Real.log (likelihood (μ i) (X i) t)) ≤
        (∑ i, Real.log (likelihood (μ i) (X i) s)) := by
  sorry

theorem scalar_weight_obstruction {m k : ℕ} (μ : Mixture m k) (ok : μ.Valid)
    (alphabet : 3 ≤ k) :
    ∃ x : Site k, shape x = .onePair ∧ (∀ s, fitchLength x s = 2) ∧
      ∀ s, s ≠ preferred x → likelihood μ x s < likelihood μ x (preferred x) := by
  sorry

theorem uniform_formula {m k : ℕ} (μ : Mixture m k) (ok : μ.Valid) (uniform : μ.Uniform)
    (x : Site k) (d : Bool) (shapeOk : shape x = if d then Shape.twoPairs else Shape.onePair) :
    weight μ x = uniformWeight μ d := by
  sorry

theorem uniform_two_pairs_dominate {m k : ℕ} (μ : Mixture m k) (alphabet : 3 ≤ k)
    (ok : μ.Valid) (uniform : μ.Uniform) :
    0 < uniformWeight μ false ∧ uniformWeight μ false < uniformWeight μ true := by
  sorry

theorem slow_rate_limits (k : ℕ) (alphabet : 3 ≤ k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => rateWeight k a b true t + Real.log t) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (b * k / (2 * a ^ 2)))) ∧
    Tendsto (rateWeight k a b false) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (1 + 2 * b / a))) := by
  sorry

theorem fast_rate_limits (k : ℕ) (alphabet : 3 ≤ k) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => rateWeight k a b true t / Real.exp (-2 * a * t)) atTop (𝓝 (2 * k : ℝ)) ∧
    Tendsto (fun t => rateWeight k a b false t / Real.exp (-2 * a * t)) atTop (𝓝 (k : ℝ)) := by
  sorry

theorem no_fixed_weight_ratio (k : ℕ) (alphabet : 3 ≤ k) (a b u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    ∃ (t : ℝ) (n₁ n₂ : ℕ), 0 < t ∧ 0 < n₁ ∧ 0 < n₂ ∧
      ((n₁ * u < n₂ * v ∧ n₂ * rateWeight k a b false t < n₁ * rateWeight k a b true t) ∨
       (n₂ * v < n₁ * u ∧ n₁ * rateWeight k a b true t < n₂ * rateWeight k a b false t)) := by
  sorry

theorem uniform_baseline_depends_on_shape {m k : ℕ} (μ : Mixture m k) (ok : μ.Valid)
    (uniform : μ.Uniform) (x y : Site k) (sameShape : shape x = shape y) :
    base μ x = base μ y := by
  sorry

theorem uniform_count_representation {n m k : ℕ} (μ : Mixture m k) (ok : μ.Valid)
    (uniform : μ.Uniform) (X : Fin n → Site k) (s : Split) :
    let n₂₂ := (Finset.univ.filter (fun i => shape (X i) = .twoPairs ∧ preferred (X i) = s)).card
    let n₂₁₁ := (Finset.univ.filter (fun i => shape (X i) = .onePair ∧ preferred (X i) = s)).card
    (∑ i, Real.log (likelihood μ (X i) s)) = (∑ i, Real.log (base μ (X i))) +
      n₂₂ * uniformWeight μ true + n₂₁₁ * uniformWeight μ false := by
  sorry

theorem finite_rank_reversal :
    let μ := oneUniform 4 (1 / 2) (1 / 2)
    let d : Site 4 := ![0, 0, 1, 1]
    let e : Site 4 := ![0, 1, 0, 2]
    (∀ s, fitchLength e s = 2) ∧ fitchLength d 0 = 1 ∧
      fitchLength d 1 = 2 ∧ fitchLength d 2 = 2 ∧
      likelihood μ d 0 = 31 / 4096 ∧ likelihood μ d 1 = 11 / 4096 ∧
      likelihood μ e 1 = 15 / 4096 ∧ likelihood μ e 0 = 9 / 4096 ∧
      ∀ s, s ≠ 1 → likelihood μ d s * (likelihood μ e s) ^ 3 <
        likelihood μ d 1 * (likelihood μ e 1) ^ 3 := by
  sorry

end WeightedQuartetsChallenge
