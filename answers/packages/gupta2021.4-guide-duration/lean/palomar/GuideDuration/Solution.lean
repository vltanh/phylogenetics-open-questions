module

public import GuideDuration.Main

@[expose] public section

namespace GuideDurationChallenge

open GuideDuration

open scoped BigOperators

/-- The boundary obtained by reweighting the three reported Table 1 cases. -/
theorem benchmark_boundary (a b c : ℚ) (weights : a + b + c = 1) :
    benchmarkDifference a b c < 0 ↔ 463 * a + 111 * b < 33 := by
  exact GuideDuration.benchmark_boundary a b c weights

/-- The rounding region for displayed Table 1 differences. -/
theorem benchmark_rounding_certificates (a b c observed : ℚ) (weights : a + b + c = 1)
    (rounding : |observed - benchmarkDifference a b c| ≤ 1 / 1000) :
    (463 * a + 111 * b < 32 → observed < 0) ∧
    (34 < 463 * a + 111 * b → 0 < observed) := by
  exact GuideDuration.benchmark_rounding_certificates a b c observed weights rounding

/-- Lemma 1, the score of each path through an ambiguity block. -/
theorem weighted_decoder_block_score (f : Law) (normalized : IsLaw f) (i : Choice) :
    scoreBlock f i = 1 + 3 * f i := by
  exact GuideDuration.weighted_decoder_block_score f normalized i

/-- Lemma 1, both SP error denominators are common pairs plus one per block. -/
theorem sp_loss_eq_block_disagreements (common blocks : ℕ) (nonempty : 0 < common)
    (prediction : Alignment blocks) (truth : Choice) :
    loss (pairs common prediction) (pairs common (uniformAlignment blocks truth)) =
      ((Finset.univ.filter fun j => prediction j ≠ truth).card : ℚ) /
        ((common + blocks : ℕ) : ℚ) := by
  exact GuideDuration.sp_loss_eq_block_disagreements common blocks nonempty prediction truth

/-- Theorem 2, the contribution of both alternatives relative to the fixed guide. -/
theorem comparison_formula (common blocks : ℕ) (p d : Law) (normalized : IsLaw d) :
    riskDifference common blocks p d =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p .guide - p .worst) * d .worst - (p .best - p .guide) * d .best) := by
  exact GuideDuration.comparison_formula common blocks p d normalized

/-- Theorem 3, the kernels have the same reversible stationary law. -/
theorem refresh_reversible (p : Law) (normalized : IsLaw p) (r : ℚ) (i j : Choice) :
    p i * kernel p r i j = p j * kernel p r j i ∧
      (∑ k, p k * kernel p r k j) = p j := by
  exact GuideDuration.refresh_reversible p normalized r i j

/-- Theorem 3, changing only the refresh rate reverses the finite-run comparison. -/
theorem opposite_finite_run_orderings (common burn samples blocks : ℕ)
    (commonPositive : 0 < common) (blocksPositive : 0 < blocks)
    (enoughSamples : 3 ≤ samples) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) :
    GuidedRisk common blocks exampleLaw <
      FullRisk common burn samples blocks exampleLaw ((1 : ℚ) / (10 * ((burn + samples : ℕ) : ℚ))) decode ∧
    FullRisk common burn samples blocks exampleLaw 1 decode <
      GuidedRisk common blocks exampleLaw := by
  exact GuideDuration.opposite_finite_run_orderings common burn samples blocks commonPositive blocksPositive enoughSamples decode modal

end GuideDurationChallenge
