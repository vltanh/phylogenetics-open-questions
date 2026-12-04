import SpectralRecovery.Main

/-! Exact Challenge interfaces. Source-reviewed; not compiled. -/

namespace SpectralRecoveryChallenge

open SpectralRecovery SpectralRecovery.Kernel SpectralRecovery.History SpectralRecovery.Hybrid
open SpectralRecovery.Sequence
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Lemma 1: reachable-state positivity and support. -/
theorem evolved_invariants (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P) :
    Nonnegative P ∧ Supported S P ∧ DiagonalPositive S P := by
  exact SpectralRecovery.Kernel.evolved_invariants κ h S P hrun

/-- Equation 3: hybrid transition normalization. -/
theorem split_kernel_total (c l r i j : E) (γ ρ : ℝ) (hlr : l ≠ r) :
    (∑ u : E, ∑ v : E, splitKernel c l r γ ρ i j u v) = 1 := by
  exact SpectralRecovery.Kernel.split_kernel_total c l r i j γ ρ hlr

/-- Equation 3: tree transition normalization. -/
theorem merge_kernel_total (C : Finset E) (p i j : E) :
    (∑ u : E, ∑ v : E, mergeKernel C p i j u v) = 1 := by
  exact SpectralRecovery.Kernel.merge_kernel_total C p i j

/-- Equation 3: hybrid support preserves all probability. -/
theorem split_mask_is_identity (S : Finset E) (P : PairState E)
    (c l r : E) (γ ρ : ℝ) (hP : Supported S P) :
    mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)) =
      push P (splitKernel c l r γ ρ) := by
  exact SpectralRecovery.Kernel.split_mask_is_identity S P c l r γ ρ hP

/-- Equation 3: tree support preserves all probability. -/
theorem merge_mask_is_identity (S C : Finset E) (P : PairState E)
    (p : E) (hP : Supported S P) :
    mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)) = push P (mergeKernel C p) := by
  exact SpectralRecovery.Kernel.merge_mask_is_identity S C P p hP

/-- Theorem 4: actual fresh-hybrid diagonal probabilities. -/
theorem evolved_hybrid_diagonals (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P)
    (c l r : E) (γ ρ : ℝ) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
    (hlr : l ≠ r) :
    push P (splitKernel c l r γ ρ) l l = P c c * leftMass γ ρ ∧
    push P (splitKernel c l r γ ρ) r r = P c c * rightMass γ ρ := by
  exact SpectralRecovery.Kernel.evolved_hybrid_diagonals κ h S P hrun c l r γ ρ hc hl hr hlr

/-- Lemma 1: arbitrary intervening-event history. -/
theorem persistent_diagonal (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E)
    (t : ℝ) (P : PairState E) (hh : Persists κ e b B t P) :
    P e e = B e e * Real.exp (-κ e * (t - b)) := by
  exact SpectralRecovery.History.persistent_diagonal κ e b B t P hh

/-- Lemma 1: positive model-derived edge records. -/
theorem records_from_reachable_births_valid (κ : E → ℝ) (h : E)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (S : E → Finset E) (hκ : ∀ e, 0 < κ e)
    (hB : ∀ e, Evolved κ h (S e) (B e)) (hmem : ∀ e, e ∈ S e)
    (hlife : ∀ e d, death e = some d → birth e < d) :
    ∀ e, (edgeFromBirth κ birth death B e).Valid := by
  exact SpectralRecovery.History.records_from_reachable_births_valid κ h birth death B S hκ hB hmem hlife

/-- Lemma 1: actual two-lineage density equals the edge profile. -/
theorem density_from_actual_histories (κ : E → ℝ)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (P : PairState E) (t : ℝ)
    (hh : ∀ e, (edgeFromBirth κ birth death B e).Active t →
      Persists κ e (birth e) (B e) t P)
    (hz : ∀ e, ¬ (edgeFromBirth κ birth death B e).Active t → P e e = 0) :
    (∑ e : E, κ e * P e e) = profileDensity (edgeFromBirth κ birth death B) t := by
  exact SpectralRecovery.History.density_from_actual_histories κ birth death B P t hh hz

/-- Theorem 4: complete model-derived lifetime recovery. -/
theorem model_derived_profiles_identifiable
    {F : Type*} [Fintype F] [DecidableEq F]
    (κ : E → ℝ) (κ' : F → ℝ)
    (b : E → ℝ) (b' : F → ℝ)
    (d : E → Option ℝ) (d' : F → Option ℝ)
    (B : E → PairState E) (B' : F → PairState F)
    (h : E) (h' : F) (S : E → Finset E) (S' : F → Finset F)
    (hκ : ∀ e, 0 < κ e) (hκ' : ∀ e, 0 < κ' e)
    (hB : ∀ e, Evolved κ h (S e) (B e))
    (hB' : ∀ e, Evolved κ' h' (S' e) (B' e))
    (hmem : ∀ e, e ∈ S e) (hmem' : ∀ e, e ∈ S' e)
    (hlife : ∀ e t, d e = some t → b e < t)
    (hlife' : ∀ e t, d' e = some t → b' e < t)
    (hsep : Function.Injective κ) (hsep' : Function.Injective κ')
    (P : ℝ → PairState E) (P' : ℝ → PairState F)
    (htrace : ∀ t, t ∉ profileEndpoints (edgeFromBirth κ b d B) →
      (∀ e, (edgeFromBirth κ b d B e).Active t →
        Persists κ e (b e) (B e) t (P t)) ∧
      (∀ e, ¬ (edgeFromBirth κ b d B e).Active t → P t e e = 0))
    (htrace' : ∀ t, t ∉ profileEndpoints (edgeFromBirth κ' b' d' B') →
      (∀ e, (edgeFromBirth κ' b' d' B' e).Active t →
        Persists κ' e (b' e) (B' e) t (P' t)) ∧
      (∀ e, ¬ (edgeFromBirth κ' b' d' B' e).Active t → P' t e e = 0))
    (heq : ∀ t,
      t ∉ profileEndpoints (edgeFromBirth κ b d B) ∪
        profileEndpoints (edgeFromBirth κ' b' d' B') →
      (∑ e : E, κ e * P t e e) = ∑ e : F, κ' e * P' t e e) :
    (∀ e, ∃! f, edgeFromBirth κ b d B e = edgeFromBirth κ' b' d' B' f) ∧
    (∀ f, ∃! e, edgeFromBirth κ' b' d' B' f = edgeFromBirth κ b d B e) := by
  exact SpectralRecovery.History.model_derived_profiles_identifiable κ κ' b b' d d' B B' h h' S S' hκ hκ' hB hB' hmem hmem' hlife hlife' hsep hsep' P P' htrace htrace' heq

/-- Lemma 2: finite Vandermonde uniqueness. -/
theorem finite_power_coefficients_unique {n : ℕ} (x c : Fin n → ℝ)
    (hx : Function.Injective x)
    (hm : ∀ j : Fin n, (∑ i : Fin n, c i * x i ^ (j : ℕ)) = 0) :
    c = 0 := by
  exact SpectralRecovery.finite_power_coefficients_unique x c hx hm

/-- Lemma 2: local spectral uniqueness. -/
theorem finite_exp_coefficients_unique_fintype {ι : Type*} [Fintype ι]
    (rates c : ι → ℝ) (hRates : Function.Injective rates) {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Ioo a b, (∑ i : ι, c i * Real.exp (rates i * t)) = 0) :
    c = 0 := by
  exact SpectralRecovery.finite_exp_coefficients_unique_fintype rates c hRates hab hf

/-- Theorem 3: arbitrary finite positive separated edge-family recovery. -/
theorem separated_profiles_identifiable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hEs : Function.Injective (fun i => (E i).rate))
    (hFs : Function.Injective (fun j => (F j).rate))
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) :
    (∀ i, ∃! j, E i = F j) ∧ (∀ j, ∃! i, F j = E i) := by
  exact SpectralRecovery.separated_profiles_identifiable E F hE hF hEs hFs heq

/-- Theorem 4: recovered endpoints determine incidence. -/
theorem recovered_incidence (e₁ e₂ f₁ f₂ : ExpEdge)
    (h₁ : e₁ = f₁) (h₂ : e₂ = f₂) : e₁.Follows e₂ ↔ f₁.Follows f₂ := by
  exact SpectralRecovery.recovered_incidence e₁ e₂ f₁ f₂ h₁ h₂

/-- Equation 5: endpoint mass from the observed amplitude. -/
theorem boundary_mass_from_amplitude (κ p b t : ℝ) (hκ : κ ≠ 0) :
    massAt (κ * p * Real.exp (κ * b)) κ t =
      p * Real.exp (-κ * (t - b)) := by
  exact SpectralRecovery.Hybrid.boundary_mass_from_amplitude κ p b t hκ

/-- Equation 6: joint inheritance and correlation inverse. -/
theorem diagonal_ratio_inverse (p γ ρ : ℝ) (hp : p ≠ 0)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    decodeGamma ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = γ ∧
    decodeRho ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = ρ := by
  exact SpectralRecovery.Hybrid.diagonal_ratio_inverse p γ ρ hp hγ hγ1

/-- Theorem 4: uniqueness of inheritance and correlation. -/
theorem pair_inheritance_injective (γ ρ γ' ρ' : ℝ)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1)
    (hL : leftMass γ ρ = leftMass γ' ρ')
    (hR : rightMass γ ρ = rightMass γ' ρ') :
    γ = γ' ∧ ρ = ρ' := by
  exact SpectralRecovery.Hybrid.pair_inheritance_injective γ ρ γ' ρ' hγ hγ1 hL hR

/-- Corollary 5: full labelled-network assembly from leaf-wise geometry. -/
theorem leafwise_geometry_assembly {H E F : Type*}
    (A : E → EdgeGeometry) (B : F → EdgeGeometry)
    (a : H → E → Prop) (b : H → F → Prop)
    (hA : Function.Injective (fun e => (A e).1))
    (hB : Function.Injective (fun f => (B f).1))
    (hcoverA : ∀ e, ∃ h, a h e) (hcoverB : ∀ f, ∃ h, b h f)
    (hlocalA : ∀ h e, a h e → ∃ f, b h f ∧ A e = B f)
    (hlocalB : ∀ h f, b h f → ∃ e, a h e ∧ B f = A e) :
    (∀ e, ∃! f, A e = B f) ∧
    (∀ f, ∃! e, B f = A e) ∧
    (∀ e f, A e = B f → ∀ h, a h e ↔ b h f) := by
  exact SpectralRecovery.leafwise_geometry_assembly A B a b hA hB hcoverA hcoverB hlocalA hlocalB

/-- Corollary 6: one of the first three local jets detects each binary event. -/
theorem at_most_three_rate_jump_detected {n : ℕ} (hn : n ≤ 3)
    (rates c : Fin n → ℝ) (hRates : Function.Injective rates) (hc : c ≠ 0) :
    (∑ i : Fin n, c i) ≠ 0 ∨
    (∑ i : Fin n, c i * rates i) ≠ 0 ∨
    (∑ i : Fin n, c i * rates i ^ 2) ≠ 0 := by
  exact SpectralRecovery.at_most_three_rate_jump_detected hn rates c hRates hc

/-- Lemma 7: actual JC pair kernel gives the match marginal. -/
theorem jc_pair_match_marginal (z : ℝ) (s : Bool) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      if decide (a = b) = s then jcPairProbability z a b else 0) =
      matchProbability z s := by
  exact SpectralRecovery.Sequence.jc_pair_match_marginal z s

/-- Lemma 7: literal linked-block score expectation. -/
theorem linked_score_moment (z : ℝ) (n : ℕ) : conditionalMoment z n = z^n := by
  exact SpectralRecovery.Sequence.linked_score_moment z n

/-- Equation 7: known-clock conditional Laplace sample. -/
theorem conditional_laplace_sample (ν t : ℝ) (k : ℕ) :
    conditionalMoment (Real.exp (-ν*t)) k = Real.exp (-(ν*(k:ℝ))*t) := by
  exact SpectralRecovery.Sequence.conditional_laplace_sample ν t k

/-- Section 5: observed linked score has absolute value at most one. -/
theorem pattern_score_bound (w : List Bool) : |patternScore w| ≤ 1 := by
  exact SpectralRecovery.Sequence.pattern_score_bound w

/-- Lemma 8: monic filter recurrence propagates prefix zeros. -/
theorem factors_zero_of_prefix (xs : List ℝ) (f : Sequence)
    (hf : applyFactors xs f = 0)
    (hinit : ∀ k < xs.length, f k = 0) : f = 0 := by
  exact SpectralRecovery.Sequence.factors_zero_of_prefix xs f hf hinit

/-- Lemma 8: derived endpoint annihilator has order at most 8B squared. -/
theorem bounded_endpoint_zero (B M : ℕ) (ts : List ExpTerm)
    (hM : M ≤ 2 * B) (hcount : ts.length ≤ 2 * M)
    (hdeg : ∀ t ∈ ts, t.factors.length < M)
    (hinit : ∀ k < 8 * B * B, termSum ts k = 0) : termSum ts = 0 := by
  exact SpectralRecovery.Sequence.bounded_endpoint_zero B M ts hM hcount hdeg hinit

/-- Lemma 8: literal endpoint fractions give the cleared sequence. -/
theorem clearing_identity (ps : List LaplacePiece)
    (hpos : ∀ p ∈ ps, 0 < p.rate) (k : ℕ) :
    commonDenominator ps k * sampleSum ps k = termSum (clearedTerms ps) k := by
  exact SpectralRecovery.Sequence.clearing_identity ps hpos k

/-- Equation 8: actual edge records give normalized endpoint samples. -/
theorem edge_sample_integral_formula (ν : ℝ) (e : ExpEdge)
    (hν : 0 < ν) (he : 0 < e.rate) (k : ℕ) :
    (pieceFromEdge ν e).sample k = edgeLaplaceIntegralFormula ν e k := by
  exact SpectralRecovery.Sequence.edge_sample_integral_formula ν e hν he k

/-- Theorem 9 finite core: first 8B squared profile samples determine all samples. -/
theorem finite_profile_laplace_extension (B : ℕ) (ν : ℝ)
    (es fs : List ExpEdge) (hν : 0 < ν)
    (he : es.length ≤ B) (hf : fs.length ≤ B)
    (her : ∀ e ∈ es, 0 < e.rate) (hfr : ∀ f ∈ fs, 0 < f.rate)
    (hinit : ∀ k < 8*B*B, profileSamples ν es k = profileSamples ν fs k) :
    profileSamples ν es = profileSamples ν fs := by
  exact SpectralRecovery.Sequence.finite_profile_laplace_extension B ν es fs hν he hf her hfr hinit

/-- Corollary 10 finite core: one global unknown clock preserves normalized edge samples. -/
theorem rescaled_edge_sample (ν : ℝ) (e : ExpEdge) (hν : 0 < ν) (k : ℕ) :
    (pieceFromEdge 1 (rescaledEdge ν e)).sample k =
      (pieceFromEdge ν e).sample k := by
  exact SpectralRecovery.Sequence.rescaled_edge_sample ν e hν k

end SpectralRecoveryChallenge
