module
public import GuideDuration.Main
public section

namespace GuideDurationChallenge
open GuideDuration
open GuideDuration.Choice
open scoped BigOperators

section
open GuideDuration
theorem benchmark_boundary (a b c : ℚ) (weights : a + b + c = 1) :
    benchmarkDifference a b c < 0 ↔ 463 * a + 111 * b < 33 :=
  GuideDuration.benchmark_boundary a b c weights
end

section
open GuideDuration
theorem benchmark_rounding_certificates (a b c observed : ℚ) (weights : a + b + c = 1)
    (rounding : |observed - benchmarkDifference a b c| ≤ 1 / 1000) :
    (463 * a + 111 * b < 32 → observed < 0) ∧
    (34 < 463 * a + 111 * b → 0 < observed) :=
  GuideDuration.benchmark_rounding_certificates a b c observed weights rounding
end

section
open GuideDuration
theorem weighted_decoder_block_score (f : Law) (normalized : IsLaw f) (i : Choice) :
    scoreBlock f i = 1 + 3 * f i :=
  GuideDuration.weighted_decoder_block_score f normalized i
end

section
open GuideDuration
theorem sp_loss_eq_block_disagreements (common blocks : ℕ) (nonempty : 0 < common)
    (prediction : Alignment blocks) (truth : Choice) :
    loss (pairs common prediction) (pairs common (uniformAlignment blocks truth)) =
      ((Finset.univ.filter fun j => prediction j ≠ truth).card : ℚ) /
        ((common + blocks : ℕ) : ℚ) :=
  GuideDuration.sp_loss_eq_block_disagreements common blocks nonempty prediction truth
end

section
open GuideDuration
theorem comparison_formula (common blocks : ℕ) (p d : Law) (normalized : IsLaw d) :
    riskDifference common blocks p d =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p .guide - p .worst) * d .worst - (p .best - p .guide) * d .best) :=
  GuideDuration.comparison_formula common blocks p d normalized
end

section
open GuideDuration
theorem refresh_reversible (p : Law) (normalized : IsLaw p) (r : ℚ) (i j : Choice) :
    p i * kernel p r i j = p j * kernel p r j i ∧
      (∑ k, p k * kernel p r k j) = p j :=
  GuideDuration.refresh_reversible p normalized r i j
end

section
open GuideDuration
theorem modal_bounds (burn samples : ℕ) (path : Fin (burn + samples) → Choice)
    (y : Choice) (opt : ∀ i, frequency (burn := burn) (samples := samples) path i ≤
      frequency (burn := burn) (samples := samples) path y) :
    retained burn samples path low ≤ (samples : ℚ) * (exampleLaw guide - exampleLaw y) ∧
    (samples : ℚ) * (exampleLaw guide - exampleLaw y) ≤ retained burn samples path high :=
  GuideDuration.modal_bounds burn samples path y opt
end

section
open GuideDuration
theorem residual_lower (burn samples : ℕ) (positive : 0 < samples)
    (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    1 - ((burn + samples : ℕ) : ℚ) * r ≤ residual burn samples r :=
  GuideDuration.residual_lower burn samples positive r lo hi
end

section
open GuideDuration
theorem sharp_envelope {I : Type} [Fintype I] (q : ℚ) (m : I → ℚ)
    (f : I → Law) (win : I → Choice) (fit : Mix q m f win) :
    leastRisk q ≤ excess m win ∧ excess m win ≤ mostRisk q :=
  GuideDuration.sharp_envelope q m f win fit
end

section
open GuideDuration
theorem envelope_attained (q : ℚ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    Attained q (leastRisk q) ∧ Attained q (mostRisk q) :=
  GuideDuration.envelope_attained q lo hi
end

section
open GuideDuration
theorem realized_difference (common blocks : ℕ) (hc : 0 < common)
    (p : Law) (hp : IsLaw p) (a : Alignment blocks) :
    realizedRisk common blocks p a - GuidedRisk common blocks p =
      (∑ j : Fin blocks, (p guide - p (a j))) / ((common + blocks : ℕ) : ℚ) :=
  GuideDuration.realized_difference common blocks hc p hp a
end

section
open GuideDuration
theorem contrast_expansion (common burn samples blocks : ℕ)
    (hc : 0 < common) (r : ℚ) (decode : Decoder burn samples blocks) :
    contrast common burn samples blocks r decode =
      (∑ path, historyWeight exampleLaw r path *
        ∑ j : Fin blocks, (exampleLaw guide - exampleLaw (decode path j))) /
      ((common + blocks : ℕ) : ℚ) :=
  GuideDuration.contrast_expansion common burn samples blocks hc r decode
end

section
open GuideDuration
theorem history_envelope (common burn samples blocks : ℕ)
    (hc : 0 < common) (hn : 0 < samples) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (decode : Decoder burn samples blocks) (modal : ModalDecoder decode) :
    (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * leastRisk (residual burn samples r) ≤
      contrast common burn samples blocks r decode ∧
    contrast common burn samples blocks r decode ≤
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * mostRisk (residual burn samples r) :=
  GuideDuration.history_envelope common burn samples blocks hc hn r lo hi decode modal
end

section
open GuideDuration
theorem sign_zones (common burn samples blocks : ℕ) (hc : 0 < common) (hb : 0 < blocks)
    (hn : 0 < samples) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (decode : Decoder burn samples blocks) (modal : ModalDecoder decode) :
    (11/15 < residual burn samples r →
      GuidedRisk common blocks exampleLaw < FullRisk common burn samples blocks exampleLaw r decode) ∧
    (residual burn samples r < 1/36 →
      FullRisk common burn samples blocks exampleLaw r decode < GuidedRisk common blocks exampleLaw) :=
  GuideDuration.sign_zones common burn samples blocks hc hb hn r lo hi decode modal
end

section
open GuideDuration
theorem every_sample_length (common burn samples blocks : ℕ)
    (commonPositive : 0 < common) (blocksPositive : 0 < blocks)
    (enoughSamples : 0 < samples) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) :
    GuidedRisk common blocks exampleLaw <
      FullRisk common burn samples blocks exampleLaw ((1 : ℚ) / (10 * ((burn + samples : ℕ) : ℚ))) decode ∧
    FullRisk common burn samples blocks exampleLaw 1 decode <
      GuidedRisk common blocks exampleLaw :=
  GuideDuration.every_sample_length common burn samples blocks commonPositive blocksPositive enoughSamples decode modal
end

section
open GuideDuration
theorem opposite_finite_run_orderings (common burn samples blocks : ℕ)
    (commonPositive : 0 < common) (blocksPositive : 0 < blocks)
    (enoughSamples : 3 ≤ samples) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) :
    GuidedRisk common blocks exampleLaw <
      FullRisk common burn samples blocks exampleLaw ((1 : ℚ) / (10 * ((burn + samples : ℕ) : ℚ))) decode ∧
    FullRisk common burn samples blocks exampleLaw 1 decode <
      GuidedRisk common blocks exampleLaw :=
  GuideDuration.opposite_finite_run_orderings common burn samples blocks commonPositive blocksPositive enoughSamples decode modal
end

section
open GuideDuration
theorem score_interval (x s e z : ℚ) (hs : 0 ≤ s) (le : s ≤ 1)
    (err : |e| ≤ 1/1000) (missing : |z| ≤ 1) :
    s * (x - 1/1000) - (1-s) ≤ s * (x+e) + (1-s)*z ∧
    s * (x+e) + (1-s)*z ≤ s * (x + 1/1000) + (1-s) :=
  GuideDuration.score_interval x s e z hs le err missing
end

section
open GuideDuration
theorem robust_guide (x s : ℚ) (hs : 0 ≤ s) (le : s ≤ 1) :
    (∀ e z : ℚ, |e| ≤ 1/1000 → |z| ≤ 1 → 0 < s*(x+e) + (1-s)*z) ↔
      1 < s*(1 + x - 1/1000) :=
  GuideDuration.robust_guide x s hs le
end

section
open GuideDuration
theorem robust_joint (x s : ℚ) (hs : 0 ≤ s) (le : s ≤ 1) :
    (∀ e z : ℚ, |e| ≤ 1/1000 → |z| ≤ 1 → s*(x+e) + (1-s)*z < 0) ↔
      1 < s*(1 - x - 1/1000) :=
  GuideDuration.robust_joint x s hs le
end

section
open GuideDuration
theorem balanced_cases (s : ℚ) (hs : 0 ≤ s) (le : s ≤ 1) :
    (∀ e z : ℚ, |e| ≤ 1/1000 → |z| ≤ 1 →
      0 < s*(benchmarkDifference (1/3) (1/3) (1/3) + e) + (1-s)*z) ↔
      375/434 < s :=
  GuideDuration.balanced_cases s hs le
end

section
open GuideDuration
theorem decoder_scores (x y z : ℚ) (nonneg : 0 ≤ y) (positive : 0 < x)
    (total : x + y + z = 1) :
    x + (1-y) + (1-z) = 1 + 2*x ∧
    2*x + (1-y) + (1-z) = 1 + 3*x ∧
    (x*(1-y)*(1-z) ≤ y*(1-x)*(1-z) ↔ x ≤ y) :=
  GuideDuration.decoder_scores x y z nonneg positive total
end

end GuideDurationChallenge
