module

public import WeightedMaxZ.Main

@[expose] public section

namespace WeightedMaxZChallenge

open WeightedMaxZ
open scoped BigOperators
noncomputable section

variable {I K A : Type*} [Fintype I] [Fintype K] [Fintype A]
  [DecidableEq A] [DecidableEq K]

theorem pair_covariance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (t : ℝ) (f g : A → ℝ) :
    pairCovariance B rate t f g =
      ∑ k, coefficient B f k * coefficient B g k * Real.exp (-(rate k * t)) := by
  exact WeightedMaxZ.pair_covariance_spectral B rate t f g

theorem iid_covariance_spectral (B : SpectralBasis A K) (f g : A → ℝ) :
    iidCovariance B f g = ∑ k, coefficient B f k * coefficient B g k := by
  exact WeightedMaxZ.iid_covariance_spectral B f g

theorem raw_covariance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (f g : A → ℝ) :
    rawCovariance B rate w d f g =
      ∑ k, coefficient B f k * coefficient B g k * factor w d (rate k) := by
  exact WeightedMaxZ.raw_covariance_spectral B rate w d f g

theorem mode_variances (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (k : K) :
    iidCovariance B (B.phi k) (B.phi k) = 1 ∧
    rawCovariance B rate w d (B.phi k) (B.phi k) = factor w d (rate k) := by
  exact WeightedMaxZ.mode_variances B rate w d k

theorem scalar_at_iff (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (γ : ℝ) :
    (∀ f : A → ℝ, rawCovariance B rate w d f f = γ * iidCovariance B f f) ↔
      ∀ k, factor w d (rate k) = γ := by
  exact WeightedMaxZ.scalar_at_iff B rate w d γ

theorem factor_antitone (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j) : Antitone (factor w d) := by
  exact WeightedMaxZ.factor_antitone w d hw hd

theorem factor_strictAnti (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j)
    (hsep : separatedSupport w d) : StrictAnti (factor w d) := by
  exact WeightedMaxZ.factor_strictAnti w d hw hd hsep

theorem factor_clones (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : cloneSupport w d) (r : ℝ) :
    factor w d r = (∑ i, w i) ^ 2 := by
  exact WeightedMaxZ.factor_clones w d hw hc r

theorem scalar_calibration_iff [Nonempty K] (B : SpectralBasis A K)
    (rate : K → ℝ) (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j) :
    (∃ γ : ℝ, ∀ f : A → ℝ,
      rawCovariance B rate w d f f = γ * iidCovariance B f f) ↔
    ((∀ k l, rate k = rate l) ∨ cloneSupport w d) := by
  exact WeightedMaxZ.scalar_calibration_iff B rate w d hw hd

theorem factor_pos (w : I → ℝ) (d : I → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : ∃ i, 0 < w i) (r : ℝ) : 0 < factor w d r := by
  exact WeightedMaxZ.factor_pos w d hw hi r

theorem generator_equal_input_iff (B : SpectralBasis A K) (rate : K → ℝ) (ρ : ℝ) :
    (∀ a b, spectralGenerator B rate a b = equalInputGenerator B ρ a b) ↔
      ∀ k, rate k = ρ := by
  exact WeightedMaxZ.generator_equal_input_iff B rate ρ

theorem raw_spectral_envelope (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i j, 0 ≤ d i j) (kmin kmax : K)
    (hmin : ∀ k, rate kmin ≤ rate k) (hmax : ∀ k, rate k ≤ rate kmax)
    (f : A → ℝ) :
    factor w d (rate kmax) * iidCovariance B f f ≤ rawCovariance B rate w d f f ∧
    rawCovariance B rate w d f f ≤ factor w d (rate kmin) * iidCovariance B f f := by
  exact WeightedMaxZ.raw_spectral_envelope B rate w d hw hd kmin kmax hmin hmax f

theorem fixed_rows_iff {R : Type*} [Nonempty R] (F : K → ℝ) (c : R → K → ℝ)
    (hpos : ∀ a, 0 < baseVariance (c a)) :
    (∃ γ : ℝ, ∀ a, modalVariance F (c a) = γ * baseVariance (c a)) ↔
    (∀ a b, modalVariance F (c a) * baseVariance (c b) =
      modalVariance F (c b) * baseVariance (c a)) := by
  exact WeightedMaxZ.fixed_rows_iff F c hpos

theorem tree_eval_correct (r : ℝ) (T : WTree) :
    (treeEval r T).1 = evaluate r (leafTerms T) ∧
    (treeEval r T).2 = evaluate r (pairTerms T) := by
  exact WeightedMaxZ.tree_eval_correct r T

theorem pair_terms_length (T : WTree) : (pairTerms T).length = (leafCount T) ^ 2 := by
  exact WeightedMaxZ.pair_terms_length T

theorem tree_eval_work (T : WTree) : evalWork T + 13 = 14 * leafCount T := by
  exact WeightedMaxZ.tree_eval_work T

theorem dna_transition_valid :
    (∀ a b, 0 < dnaTransition a b) ∧
    (∀ a, ∑ b, dnaTransition a b = 1) ∧
    (∀ a b, dnaTransition a b = dnaTransition b a) := by
  exact WeightedMaxZ.dna_transition_valid

theorem dna_distinct_variance_factors :
    dnaOneVariance dnaContrastSlow = 1 ∧
    dnaOneVariance dnaContrastFast = 1 ∧
    dnaTwoVariance dnaContrastSlow = 3 / 4 ∧
    dnaTwoVariance dnaContrastFast = 5 / 8 := by
  exact WeightedMaxZ.dna_distinct_variance_factors

theorem dna_no_all_score_scalar :
    ¬∃ γ : ℝ, ∀ f : Fin 4 → ℝ, dnaTwoVariance f = γ * dnaOneVariance f := by
  exact WeightedMaxZ.dna_no_all_score_scalar

theorem dna_indicators_share_scalar (a : Fin 4) :
    dnaOneVariance (dnaIndicator a) = 3 / 16 ∧
    dnaTwoVariance (dnaIndicator a) = 1 / 8 ∧
    dnaTwoVariance (dnaIndicator a) = (2 / 3 : ℝ) * dnaOneVariance (dnaIndicator a) := by
  exact WeightedMaxZ.dna_indicators_share_scalar a

end
end WeightedMaxZChallenge
