module

public import CircularRadius.Main

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace CircularRadiusChallenge
open CircularRadius

theorem pair_radius_iff
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (b : S → P → ℝ) (a : P → ℝ) (r : ℝ)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p, a p * b s p)
    (hnorm : 0 < l1 a) :
    PairHasRadius edges b a r ↔ r * l1 a ≤ signal edges b a := by
  exact CircularRadius.pair_radius_iff edges b a r hgap hnorm

theorem linear_radius_iff_ratios
    {I P S : Type*} [Fintype P] [DecidableEq S]
    (edges : I → Finset S) (b : S → P → ℝ) (a : I → P → ℝ) (r : ℝ)
    (hgap : ∀ i j : I, i ≠ j → ∀ s ∈ edges i,
      0 ≤ ∑ p, (a j p - a i p) * b s p)
    (hnorm : ∀ i j : I, i ≠ j → 0 < l1 (fun p => a j p - a i p)) :
    LinearHasRadius edges b a r ↔
      ∀ i j : I, i ≠ j → r ≤
        signal (edges i) b (fun p => a j p - a i p) /
          l1 (fun p => a j p - a i p) := by
  exact CircularRadius.linear_radius_iff_ratios edges b a r hgap hnorm

theorem normalized_length (i : SystemId) (w : ℕ → ℝ) :
    score coefficients i (splitMetric i w) = ∑ s ∈ system i, w s := by
  exact CircularRadius.normalized_length i w

theorem canonical_exact_third_radius : ExactThirdRadius coefficients := by
  exact CircularRadius.canonical_exact_third_radius

theorem midpoint_error_bounds :
    (∀ p : Coord, |midpoint p - splitMetric witnessS weightsS p| ≤ 1 / 3) ∧
    (∀ p : Coord, |midpoint p - splitMetric witnessU weightsU p| ≤ 1 / 3) := by
  exact CircularRadius.midpoint_error_bounds

theorem midpoint_scores :
    score coefficients witnessS midpoint = 37 / 4 ∧
    score coefficients witnessU midpoint = 37 / 4 ∧
    ∀ i : SystemId, 37 / 4 ≤ score coefficients i midpoint := by
  exact CircularRadius.midpoint_scores

theorem no_reconstruction_above_third
    (reconstruct : (Coord → ℝ) → SystemId) (r : ℝ) (hr : 1 / 3 < r) :
    ¬ReconstructionHasRadius reconstruct r := by
  exact CircularRadius.no_reconstruction_above_third reconstruct r hr

theorem circular_radius_counterexample :
    orbit.card = 30 ∧
    (Finset.univ.image system = orbit) ∧ Function.Injective system ∧
    (∀ i : SystemId, (compatibleTours i).card = 2) ∧
    (∀ (i : SystemId) (p : Coord),
      (coefficients i p : ℚ) / 8 = canonicalCoefficient i p) ∧
    NormalizedStrictlyConsistent coefficients ∧ RelabellingInvariant coefficients ∧
    ExactThirdRadius coefficients ∧
    (∀ i j : SystemId, i ≠ j → 1 ≤ (system i \ system j).card) ∧
    (system witnessS \ system witnessU).card = 1 ∧ witnessS ≠ witnessU := by
  exact CircularRadius.circular_radius_counterexample

end CircularRadiusChallenge
