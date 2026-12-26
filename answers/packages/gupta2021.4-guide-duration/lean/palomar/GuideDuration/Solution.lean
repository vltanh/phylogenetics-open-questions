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

section
theorem record_probability_bound {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (m x : I → ℚ) (u y : J → ℚ) (v z : K → ℚ)
    (hx : ContrastLaw m x) (hy : ContrastLaw u y) (hz : ContrastLaw v z)
    (null : meanContrast m x + meanContrast u y + meanContrast v z ≤ 0)
    (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1/1000) :
    recordProbability m x u y v z e ≤ nullMaximum e :=
  GuideDuration.record_probability_bound m x u y v z hx hy hz null e lo hi
end

section
theorem record_probability_attained (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1/1000) :
    ∃ m x u y v z : Bool → ℚ, ContrastLaw m x ∧ ContrastLaw u y ∧ ContrastLaw v z ∧
      meanContrast m x + meanContrast u y + meanContrast v z = 0 ∧
      recordProbability m x u y v z e = nullMaximum e :=
  GuideDuration.record_probability_attained e lo hi
end

section
theorem record_endpoints :
    nullMaximum 0 = 4133089/6166160 ∧ nullMaximum (1/1000) = 344763/513011 :=
  GuideDuration.record_endpoints
end

section
theorem rejection_lower_bound (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1/1000)
    (test : ℚ → ℚ → ℚ → ℚ) (pos : ∀ a b c, 0 ≤ test a b c)
    (q : ℚ) (band : ∀ a b c, |a-430/1000| ≤ e → |b-78/1000| ≤ e →
      |c-(-33/1000)| ≤ e → q ≤ test a b c) :
    ∃ m x u y v z : Bool → ℚ, ContrastLaw m x ∧ ContrastLaw u y ∧ ContrastLaw v z ∧
      meanContrast m x + meanContrast u y + meanContrast v z = 0 ∧
      q * nullMaximum e ≤ ∑ k, ∑ j, ∑ i, m i * u j * v k * test (x i) (y j) (z k) :=
  GuideDuration.rejection_lower_bound e lo hi test pos q band
end

section
theorem score_optimal_iff (blocks : ℕ) (f : Law) (hf : IsLaw f) (a : Alignment blocks) :
    ScoreOptimal f a ↔ ∀ j i, f i ≤ f (a j) :=
  GuideDuration.score_optimal_iff blocks f hf a
end

section
theorem score_decoder_iff (h n blocks : ℕ) (hn : 0 < n) (decode : Decoder h n blocks) :
    (∀ path, ScoreOptimal (empirical h n path) (decode path)) ↔ ModalDecoder decode :=
  GuideDuration.score_decoder_iff h n blocks hn decode
end

section
theorem mean_choice_law {I : Type} [Fintype I] (blocks : ℕ) (hb : 0 < blocks)
    (m : I → ℚ) (nonneg : ∀ x, 0 ≤ m x) (total : ∑ x, m x = 1)
    (predict : I → Alignment blocks) : IsLaw (meanChoice blocks m predict) :=
  GuideDuration.mean_choice_law blocks hb m nonneg total predict
end

section
theorem mixed_comparison {I : Type} [Fintype I] (common blocks : ℕ)
    (hc : 0 < common) (hb : 0 < blocks) (p : Law) (hp : IsLaw p)
    (m : I → ℚ) (nonneg : ∀ x, 0 ≤ m x) (total : ∑ x, m x = 1)
    (predict : I → Alignment blocks) :
    (∑ x, m x * realizedRisk common blocks p (predict x)) - GuidedRisk common blocks p =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p guide - p worst) * meanChoice blocks m predict worst -
          (p best - p guide) * meanChoice blocks m predict best) :=
  GuideDuration.mixed_comparison common blocks hc hb p hp m nonneg total predict
end

section
theorem retained_second_moment (p f : Law) (hp : IsLaw p) (zero : ∑ i, p i * f i = 0)
    (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) (h n : ℕ) :
    r * ∑ path, historyWeight p r path * (retained h n path f)^2 ≤
      (2-r) * ∑ path, historyWeight p r path * retained h n path (fun i => (f i)^2) :=
  GuideDuration.retained_second_moment p f hp zero r lo hi h n
end

section
theorem modal_regret_lower (p : Law) (hp : IsLaw p) (hw : p worst ≤ p best)
    (hg : p guide ≤ p best) (h n : ℕ) (hn : 0 < n) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (pick : (Fin (h+n) → Choice) → Choice)
    (modal : ∀ path, frequency (burn := h) (samples := n) path worst ≤
      frequency (burn := h) (samples := n) path (pick path)) :
    (p best - p worst) * (p worst * (1-r+r*p worst)^n) ≤
      ∑ path, historyWeight p r path * (p best - p (pick path)) :=
  GuideDuration.modal_regret_lower p hp hw hg h n hn r lo hi pick modal
end

section
theorem modal_regret_upper (p : Law) (hp : IsLaw p) (hw : p worst < p best)
    (hg : p guide < p best) (h n : ℕ) (hn : 0 < n) (r : ℚ) (lo : 0 < r) (hi : r ≤ 1)
    (pick : (Fin (h+n) → Choice) → Choice)
    (modal : ∀ path, frequency (burn := h) (samples := n) path best ≤
      frequency (burn := h) (samples := n) path (pick path)) :
    ∑ path, historyWeight p r path * (p best - p (pick path)) ≤
      (2-r) * momentBound p / (n*r) :=
  GuideDuration.modal_regret_upper p hp hw hg h n hn r lo hi pick modal
end

section
theorem best_risk_difference (common blocks : ℕ) (hc : 0 < common)
    (p : Law) (hp : IsLaw p) (a : Alignment blocks) :
    realizedRisk common blocks p a - bestRisk common blocks p =
      (∑ j, (p best - p (a j))) / ((common + blocks : ℕ) : ℚ) :=
  GuideDuration.best_risk_difference common blocks hc p hp a
end

section
theorem regret_bounds (common blocks h n : ℕ) (hc : 0 < common) (hn : 0 < n)
    (p : Law) (hp : IsLaw p) (hw : p worst < p best) (hg : p guide < p best)
    (r : ℚ) (lo : 0 < r) (hi : r ≤ 1)
    (decode : Decoder h n blocks) (modal : ModalDecoder decode) :
    (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p best - p worst) * (p worst * (1-r+r*p worst)^n)) ≤
      FullRisk common h n blocks p r decode - bestRisk common blocks p ∧
    FullRisk common h n blocks p r decode - bestRisk common blocks p ≤
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * ((2-r) * momentBound p / (n*r)) :=
  GuideDuration.regret_bounds common blocks h n hc hn p hp hw hg r lo hi decode modal
end

section
theorem example_moment_bound : momentBound exampleLaw = 24/5 :=
  GuideDuration.example_moment_bound
end

section
theorem finite_win (common blocks h n : ℕ) (hc : 0 < common) (hb : 0 < blocks) (hn : 0 < n)
    (r : ℚ) (lo : 0 < r) (hi : r ≤ 1) (enough : 16 * (2-r) < n*r)
    (decode : Decoder h n blocks) (modal : ModalDecoder decode) :
    FullRisk common h n blocks exampleLaw r decode < GuidedRisk common blocks exampleLaw :=
  GuideDuration.finite_win common blocks h n hc hb hn r lo hi enough decode modal
end

section
open Filter
open scoped Topology
theorem risk_limit_iff (common blocks : ℕ) (hc : 0 < common) (hb : 0 < blocks)
    (p : Law) (hp : IsLaw p) (pos : 0 < p worst) (hw : p worst < p best) (hg : p guide < p best)
    (h : ℕ → ℕ) (r : ℕ → ℚ) (valid : ∀ n, 0 < n → 0 < r n ∧ r n ≤ 1)
    (decode : ∀ n, Decoder (h n) n blocks) (modal : ∀ n, 0 < n → ModalDecoder (decode n)) :
    Tendsto (fun n => (FullRisk common (h n) n blocks p (r n) (decode n) : ℝ))
        atTop (𝓝 (bestRisk common blocks p : ℝ)) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (r n : ℝ)) atTop atTop :=
  GuideDuration.risk_limit_iff common blocks hc hb p hp pos hw hg h r valid decode modal
end

end GuideDurationChallenge
