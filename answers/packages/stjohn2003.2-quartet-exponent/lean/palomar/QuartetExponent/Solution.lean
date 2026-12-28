module

public import QuartetExponent.Main

@[expose] public section

open scoped BigOperators

noncomputable section

namespace QuartetExponentChallenge

open QuartetExponent

theorem squared_distribution_gap (p q : State → ℝ)
    (pnonneg : ∀ i, 0 ≤ p i) (qnonneg : ∀ i, 0 ≤ q i)
    (psum : ∑ i, p i = 1) (qsum : ∑ i, q i = 1) :
    (∑ i, (p i - q i)^2) ≤ 2 := by
  exact QuartetExponent.squared_distribution_gap p q pnonneg qnonneg psum qsum

theorem uniform_mixture_kl_cap (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (μ ν : State → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i)
    (sμ : ∑ i, μ i = 1) (sν : ∑ i, ν i = 1) :
    (∑ i, ((1 - θ)/4 + θ * μ i) *
        Real.log (((1 - θ)/4 + θ * μ i) / ((1 - θ)/4 + θ * ν i))) ≤
      8 * θ^2 / (1 - θ) := by
  exact QuartetExponent.uniform_mixture_kl_cap θ hθ hθ1 μ ν hμ hν sμ sν

theorem corrected_distance_band (d f observed : ℝ)
    (h : |observed - trueMismatch d| ≤
      (3 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * d) * (1 - Real.exp (-(4 / 9 : ℝ) * f))) :
    0 < 1 - (4 / 3 : ℝ) * observed ∧
      |-(3 / 4 : ℝ) * Real.log (1 - (4 / 3 : ℝ) * observed) - d| ≤ f / 3 := by
  exact QuartetExponent.corrected_distance_band d f observed h

theorem four_point_margin (d estimated : Fin 4 → Fin 4 → ℝ) (f : ℝ) (hf : 0 < f)
    (target : Split)
    (gap : ∀ alternative, alternative ≠ target → 2 * f ≤ pairSums d alternative - pairSums d target)
    (error : ∀ i j, i < j → |estimated i j - d i j| ≤ f / 3) :
    ∀ alternative, alternative ≠ target → pairSums estimated target < pairSums estimated alternative := by
  exact QuartetExponent.four_point_margin d estimated f hf target gap error

theorem endpoint_projection_bounds (D surplus deficit first last length : ℕ)
    (ordered : first ≤ last) (onPath : last ≤ D)
    (near : D + surplus ≤ length + deficit)
    (depth : length ≤ (last - first) + 2 + 2 * surplus)
    (fewSurplus : surplus ≤ deficit) :
    first ≤ 2 * deficit + 2 ∧ D - last ≤ 2 * deficit + 2 := by
  exact QuartetExponent.endpoint_projection_bounds D surplus deficit first last length ordered onPath near depth fewSurplus

theorem endpoint_pair_cap {L : Type*} [LinearOrder L]
    (pairs : Finset (L × L)) (left right : Finset L) (j : ℕ)
    (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (cover : ∀ p ∈ pairs, (p.1 ∈ left ∧ p.2 ∈ right) ∨ (p.2 ∈ left ∧ p.1 ∈ right))
    (leftSize : left.card ≤ 3 * (j + 1))
    (rightSize : right.card ≤ 3 * (j + 1)) :
    pairs.card ≤ 9 * (j + 1)^2 := by
  exact QuartetExponent.endpoint_pair_cap pairs left right j ordered cover leftSize rightSize

theorem sample_lower_from_information (n : ℕ) (hn : 5 ≤ n)
    (g delta divergence : ℝ) (hg : 0 < g) (k : ℕ)
    (cap : divergence ≤ 8 * (theta n g)^2 / (1 - theta n g))
    (test : (1 - 2 * delta) * Real.log ((1 - delta) / delta) ≤ (k : ℝ) * divergence) :
    lowerSites n g delta ≤ (k : ℝ) := by
  exact QuartetExponent.sample_lower_from_information n hn g delta divergence hg k cap test

theorem nearby_mismatch_gap_pos (g : ℝ) (hg : 0 < g) : 0 < nearbyGap g := by
  exact QuartetExponent.nearby_mismatch_gap_pos g hg

theorem deficit_exponential_bound (u beta : ℝ) (hu : 1 ≤ u) (hbeta : 0 ≤ beta) (j : ℕ) :
    Real.exp (-u * (1 + beta)^j) ≤ Real.exp (-u) * (Real.exp (-beta))^j := by
  exact QuartetExponent.deficit_exponential_bound u beta hu hbeta j

end QuartetExponentChallenge
