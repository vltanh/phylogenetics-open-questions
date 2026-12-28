module

public import SpectralRecovery

set_option autoImplicit false

@[expose] public section

namespace SpectralRecoveryChallenge
open SpectralRecovery SpectralRecovery.Kernel SpectralRecovery.History SpectralRecovery.Hybrid
open SpectralRecovery.Sequence SpectralRecovery.Marked MeasureTheory
open scoped Classical

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem split_kernel_total (c l r i j : E) (γ ρ : ℝ) (hlr : l ≠ r) :
    (∑ u : E, ∑ v : E, splitKernel c l r γ ρ i j u v) = 1 := by
  exact SpectralRecovery.Kernel.split_kernel_total c l r i j γ ρ hlr
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem merge_kernel_total (C : Finset E) (p i j : E) :
    (∑ u : E, ∑ v : E, mergeKernel C p i j u v) = 1 := by
  exact SpectralRecovery.Kernel.merge_kernel_total C p i j
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem split_mask_is_identity (S : Finset E) (P : PairState E)
    (c l r : E) (γ ρ : ℝ) (hP : Supported S P) :
    mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)) =
      push P (splitKernel c l r γ ρ) := by
  exact SpectralRecovery.Kernel.split_mask_is_identity S P c l r γ ρ hP
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem merge_mask_is_identity (S C : Finset E) (P : PairState E)
    (p : E) (hP : Supported S P) :
    mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)) = push P (mergeKernel C p) := by
  exact SpectralRecovery.Kernel.merge_mask_is_identity S C P p hP
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem evolved_invariants (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P) :
    Nonnegative P ∧ Supported S P ∧ DiagonalPositive S P := by
  exact SpectralRecovery.Kernel.evolved_invariants κ h S P hrun
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem evolved_hybrid_diagonals (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P)
    (c l r : E) (γ ρ : ℝ) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
    (hlr : l ≠ r) :
    push P (splitKernel c l r γ ρ) l l = P c c * leftMass γ ρ ∧
    push P (splitKernel c l r γ ρ) r r = P c c * rightMass γ ρ := by
  exact SpectralRecovery.Kernel.evolved_hybrid_diagonals κ h S P hrun c l r γ ρ hc hl hr hlr
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem persistent_diagonal (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E)
    (t : ℝ) (P : PairState E) (hh : Persists κ e b B t P) :
    P e e = B e e * Real.exp (-κ e * (t - b)) := by
  exact SpectralRecovery.History.persistent_diagonal κ e b B t P hh
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem records_from_reachable_births_valid (κ : E → ℝ) (h : E)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (S : E → Finset E) (hκ : ∀ e, 0 < κ e)
    (hB : ∀ e, Evolved κ h (S e) (B e)) (hmem : ∀ e, e ∈ S e)
    (hlife : ∀ e d, death e = some d → birth e < d) :
    ∀ e, (edgeFromBirth κ birth death B e).Valid := by
  exact SpectralRecovery.History.records_from_reachable_births_valid κ h birth death B S hκ hB hmem hlife
end

section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem density_from_actual_histories (κ : E → ℝ)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (P : PairState E) (t : ℝ)
    (hh : ∀ e, (edgeFromBirth κ birth death B e).Active t →
      Persists κ e (birth e) (B e) t P)
    (hz : ∀ e, ¬ (edgeFromBirth κ birth death B e).Active t → P e e = 0) :
    (∑ e : E, κ e * P e e) = profileDensity (edgeFromBirth κ birth death B) t := by
  exact SpectralRecovery.History.density_from_actual_histories κ birth death B P t hh hz
end

theorem evolved {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (ht : 0 ≤ t) :
    Evolved G.rate G.leaf (G.live t) (G.post t) := by
  exact SpectralRecovery.Dated.evolved G t ht

theorem persists {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (ht : 0 ≤ t) (i : E) (hi : i ∈ G.live t) :
    Persists G.rate i (G.birth i) (G.post (G.birth i)) t (G.post t) := by
  exact SpectralRecovery.Dated.persists G t ht i hi

theorem hazard_density {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (ht : t ∉ ages G.birth) :
    G.hazard t = profileDensity G.records t := by
  exact SpectralRecovery.Dated.hazard_density G t ht

theorem probability {E : Type*} [Fintype E] (G : Dated E)
    : Integrable G.hazard ∧ 0 ≤ G.hazard ∧ (∫ x, G.hazard x) = 1 := by
  exact SpectralRecovery.Dated.probability G

theorem finite_power_coefficients_unique {n : ℕ} (x c : Fin n → ℝ)
    (hx : Function.Injective x)
    (hm : ∀ j : Fin n, (∑ i : Fin n, c i * x i ^ (j : ℕ)) = 0) :
    c = 0 := by
  exact SpectralRecovery.finite_power_coefficients_unique x c hx hm

theorem finite_exp_coefficients_unique_fintype {ι : Type*} [Fintype ι]
    (rates c : ι → ℝ) (hRates : Function.Injective rates) {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Ioo a b, (∑ i : ι, c i * Real.exp (rates i * t)) = 0) :
    c = 0 := by
  exact SpectralRecovery.finite_exp_coefficients_unique_fintype rates c hRates hab hf

theorem jc_pair_match_marginal (z : ℝ) (s : Bool) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      if decide (a = b) = s then jcPairProbability z a b else 0) =
      matchProbability z s := by
  exact SpectralRecovery.Sequence.jc_pair_match_marginal z s

theorem linked_score_moment (z : ℝ) (n : ℕ) : conditionalMoment z n = z^n := by
  exact SpectralRecovery.Sequence.linked_score_moment z n

theorem conditional_laplace_sample (ν t : ℝ) (k : ℕ) :
    conditionalMoment (Real.exp (-ν*t)) k = Real.exp (-(ν*(k:ℝ))*t) := by
  exact SpectralRecovery.Sequence.conditional_laplace_sample ν t k

theorem pattern_score_bound (w : List Bool) : |patternScore w| ≤ 1 := by
  exact SpectralRecovery.Sequence.pattern_score_bound w

theorem mask_moments {f : ℝ → ℝ} {ν : ℝ}
    (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (L : ℕ) (hz : ∀ w : List Bool, w.length = L → maskLaw f ν w = 0)
    (k : ℕ) (hk : k ≤ L) : (∫ t, f t * Real.exp (-ν*t)^k) = 0 := by
  exact SpectralRecovery.mask_moments hf hs hν L hz k hk

theorem edge_sample_integral_formula (ν : ℝ) (e : ExpEdge)
    (hν : 0 < ν) (he : 0 < e.rate) (k : ℕ) :
    (pieceFromEdge ν e).sample k = edgeLaplaceIntegralFormula ν e k := by
  exact SpectralRecovery.Sequence.edge_sample_integral_formula ν e hν he k

theorem edge_power_integral (e : ExpEdge) (he : e.Valid)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (∫ t, e.coeff t * Real.exp (-e.rate*t) * Real.exp (-ν*t)^k) =
    (pieceFromEdge ν e).sample k := by
  exact SpectralRecovery.edge_power_integral e he hν k

theorem profile_power_integral {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) (he : ∀ i, (E i).Valid)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (∫ t, profileDensity E t * Real.exp (-ν*t)^k) = profileSamples ν (flatten E) k := by
  exact SpectralRecovery.profile_power_integral E he hν k

theorem continuous_moments {f : ℝ → ℝ} {ν : ℝ}
    (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (hm : ∀ k : ℕ, (∫ t, f t * Real.exp (-ν*t)^k) = 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t, f t * φ (Real.exp (-ν*t))) = 0 := by
  exact SpectralRecovery.continuous_moments hf hs hν hm hφ

theorem clock_moment_unique {f : ℝ → ℝ} {ν : ℝ}
    (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (hm : ∀ k : ℕ, (∫ t, f t * Real.exp (-ν*t)^k) = 0)
    {x : ℝ} (hx : ContinuousAt f x) : f x = 0 := by
  exact SpectralRecovery.clock_moment_unique hf hs hν hm hx

theorem all_samples_profile {ι κ : Type*} [Fintype ι] [Fintype κ] {ν : ℝ}
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hν : 0 < ν)
    (hz : profileSamples ν (flatten E) = profileSamples ν (flatten F))
    (t : ℝ) (h : t ∉ profileEndpoints E ∪ profileEndpoints F) :
    profileDensity E t = profileDensity F t := by
  exact SpectralRecovery.all_samples_profile E F hE hF hs ht hν hz t h

theorem time_iff_spectrum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth) :
    SameTimeLaw E F ↔ spectrum E = spectrum F := by
  exact SpectralRecovery.time_iff_spectrum E F hE hF hs ht

theorem same_rates {E F : Type*} [Fintype E] [Fintype F]
    (P : E → ExpEdge) (Q : F → ExpEdge)
    (hP : ∀ i, (P i).Valid) (hQ : ∀ j, (Q j).Valid) (he : spectrum P = spectrum Q) :
    profileRates P = profileRates Q := by
  exact SpectralRecovery.same_rates P Q hP hQ he

theorem separated_profiles_identifiable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hEs : Function.Injective (fun i => (E i).rate))
    (hFs : Function.Injective (fun j => (F j).rate))
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) :
    (∀ i, ∃! j, E i = F j) ∧ (∀ j, ∃! i, F j = E i) := by
  exact SpectralRecovery.separated_profiles_identifiable E F hE hF hEs hFs heq

section
variable {E : Type*} [Fintype E] [DecidableEq E]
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
end

theorem tracked_identification {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (ht : Trackable E) (hs : Trackable F) (heq : spectrum E = spectrum F) :
    (∀ i, ∃! j, E i = F j) ∧ (∀ j, ∃! i, F j = E i) := by
  exact SpectralRecovery.tracked_identification E F hE hF ht hs heq

theorem recovered_incidence (e₁ e₂ f₁ f₂ : ExpEdge)
    (h₁ : e₁ = f₁) (h₂ : e₂ = f₂) : e₁.Follows e₂ ↔ f₁.Follows f₂ := by
  exact SpectralRecovery.recovered_incidence e₁ e₂ f₁ f₂ h₁ h₂

theorem boundary_mass_from_amplitude (κ p b t : ℝ) (hκ : κ ≠ 0) :
    massAt (κ * p * Real.exp (κ * b)) κ t =
      p * Real.exp (-κ * (t - b)) := by
  exact SpectralRecovery.Hybrid.boundary_mass_from_amplitude κ p b t hκ

theorem diagonal_ratio_inverse (p γ ρ : ℝ) (hp : p ≠ 0)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    decodeGamma ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = γ ∧
    decodeRho ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = ρ := by
  exact SpectralRecovery.Hybrid.diagonal_ratio_inverse p γ ρ hp hγ hγ1

theorem pair_inheritance_injective (γ ρ γ' ρ' : ℝ)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1)
    (hL : leftMass γ ρ = leftMass γ' ρ')
    (hR : rightMass γ ρ = rightMass γ' ρ') :
    γ = γ' ∧ ρ = ρ' := by
  exact SpectralRecovery.Hybrid.pair_inheritance_injective γ ρ γ' ρ' hγ hγ1 hL hR

theorem decode_iff {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (c l r : E) (γ ρ : ℝ) :
    G.HybridAt t c l r γ ρ ↔ G.Geometry t c l r ∧
      decode (G.records c) (G.records l) (G.records r) t = (γ,ρ) := by
  exact SpectralRecovery.Dated.decode_iff G t c l r γ ρ

theorem time_identification {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)
    (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (h : ∀ s : Set ℝ, MeasurableSet s →
      (∫ t in s, G.hazard t) = ∫ t in s, H.hazard t) : G.Identical H := by
  exact SpectralRecovery.Dated.time_identification G H hG hH h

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

theorem at_most_three_rate_jump_detected {n : ℕ} (hn : n ≤ 3)
    (rates c : Fin n → ℝ) (hRates : Function.Injective rates) (hc : c ≠ 0) :
    (∑ i : Fin n, c i) ≠ 0 ∨
    (∑ i : Fin n, c i * rates i) ≠ 0 ∨
    (∑ i : Fin n, c i * rates i ^ 2) ≠ 0 := by
  exact SpectralRecovery.at_most_three_rate_jump_detected hn rates c hRates hc

theorem full_support {E : Type*} [Fintype E] (G : Dated E)
    (hm : G.Mixing) (t : ℝ) (ht : 0 ≤ t) :
    PairPositive (G.live t) (G.post t) := by
  exact SpectralRecovery.Dated.full_support G hm t ht

theorem split_jump {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c l r : E) (γ ρ : ℝ) (he : G.event t = .split c l r γ ρ) :
    jumpMass G.records t = -(2 * G.pre t ht c c * crossMass γ ρ) := by
  exact SpectralRecovery.Dated.split_jump G t ht ha c l r γ ρ he

theorem join_jump {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (C : Finset E) (p : E) (he : G.event t = .join C p) :
    jumpMass G.records t = (∑ i ∈ C, ∑ j ∈ C, G.pre t ht i j) -
      ∑ i ∈ C, G.pre t ht i i := by
  exact SpectralRecovery.Dated.join_jump G t ht ha C p he

theorem hybrid_detection {E : Type*} [Fintype E] (G : Dated E)
    (t : ℝ) (ht : 0 < t) :
    jumpMass G.records t < 0 ↔ G.HybridAge t ∧ (G.event t).Mixing := by
  exact SpectralRecovery.Dated.hybrid_detection G t ht

theorem merge_detection {E : Type*} [Fintype E] (G : Dated E)
    (hm : G.Mixing) (t : ℝ) (ht : 0 < t) :
    0 < jumpMass G.records t ↔ G.MergeAge t := by
  exact SpectralRecovery.Dated.merge_detection G hm t ht

theorem same_size {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)
    (H : Dated F) (hm : G.Mixing) (hn : H.Mixing)
    (hr : G.Reduced) (hs : H.Reduced) (he : spectrum G.records = spectrum H.records) :
    ages G.birth = ages H.birth ∧ Fintype.card E = Fintype.card F := by
  exact SpectralRecovery.Dated.same_size G H hm hn hr hs he

theorem same_records {E : Type*} [Fintype E] (G H : Dated E)
    {q : ℝ} (hq : q < 1) (hg : G.Fixed q) (hh : H.Fixed q)
    (he : spectrum G.records = spectrum H.records)
    (h₀ : G.leaf = H.leaf) (h₁ : G.birth = H.birth)
    (h₂ : G.death = H.death) (h₃ : G.rate = H.rate)
    (hdir : ∀ t ∈ ages G.birth, (G.event t).direction = (H.event t).direction) :
    G.records = H.records := by
  exact SpectralRecovery.Dated.same_records G H hq hg hh he h₀ h₁ h₂ h₃ hdir

theorem finite_fiber {F : Type*} [Fintype F]
    (G : Dated F) (E : Type*) [Fintype E]
    (q : ℝ) (hq : q < 1) (hr : G.Reduced) (hf : G.Fixed q) :
    (G.Alternatives q E).Finite ∧
      ((G.Alternatives q E).Nonempty → Fintype.card F = Fintype.card E) := by
  exact SpectralRecovery.Dated.finite_fiber G E q hq hr hf

theorem clearing_identity (ps : List LaplacePiece)
    (hpos : ∀ p ∈ ps, 0 < p.rate) (k : ℕ) :
    commonDenominator ps k * sampleSum ps k = termSum (clearedTerms ps) k := by
  exact SpectralRecovery.Sequence.clearing_identity ps hpos k

theorem factors_zero_of_prefix (xs : List ℝ) (f : Sequence)
    (hf : applyFactors xs f = 0)
    (hinit : ∀ k < xs.length, f k = 0) : f = 0 := by
  exact SpectralRecovery.Sequence.factors_zero_of_prefix xs f hf hinit

theorem bounded_endpoint_zero (B M : ℕ) (ts : List ExpTerm)
    (hM : M ≤ 2 * B) (hcount : ts.length ≤ 2 * M)
    (hdeg : ∀ t ∈ ts, t.factors.length < M)
    (hinit : ∀ k < 8 * B * B, termSum ts k = 0) : termSum ts = 0 := by
  exact SpectralRecovery.Sequence.bounded_endpoint_zero B M ts hM hcount hdeg hinit

theorem finite_profile_laplace_extension (B : ℕ) (ν : ℝ)
    (es fs : List ExpEdge) (hν : 0 < ν)
    (he : es.length ≤ B) (hf : fs.length ≤ B)
    (her : ∀ e ∈ es, 0 < e.rate) (hfr : ∀ f ∈ fs, 0 < f.rate)
    (hinit : ∀ k < 8*B*B, profileSamples ν es k = profileSamples ν fs k) :
    profileSamples ν es = profileSamples ν fs := by
  exact SpectralRecovery.Sequence.finite_profile_laplace_extension B ν es fs hν he hf her hfr hinit

theorem grouped_determination (ps qs : List LaplacePiece) (xs : List ℝ)
    (hp : ∀ p ∈ ps, 0 < p.rate ∧ p.leftNode ∈ xs ∧ p.rightNode ∈ xs)
    (hq : ∀ q ∈ qs, 0 < q.rate ∧ q.leftNode ∈ xs ∧ q.rightNode ∈ xs)
    (hinit : ∀ k < xs.length * (ps.length + qs.length), sampleSum ps k = sampleSum qs k) :
    sampleSum ps = sampleSum qs := by
  exact SpectralRecovery.grouped_determination ps qs xs hp hq hinit

theorem fixed_mask_profile {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hL : Linked E) (hR : Linked F) (ν : ℝ) (hν : 0 < ν) (L : ℕ)
    (hsize : (births E ∪ births F).card * (Fintype.card ι + Fintype.card κ) ≤ L+1)
    (hz : ∀ w : List Bool, w.length = L →
      maskLaw (profileDensity E) ν w = maskLaw (profileDensity F) ν w) :
    ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t := by
  exact SpectralRecovery.fixed_mask_profile E F hE hF hs ht hL hR ν hν L hsize hz

theorem masks_iff_spectrum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hL : Linked E) (hR : Linked F) (ν : ℝ) (hν : 0 < ν) (B : ℕ)
    (hp : Fintype.card ι ≤ B) (hq : Fintype.card κ ≤ B) :
    (∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw (profileDensity E) ν w = maskLaw (profileDensity F) ν w) ↔
      spectrum E = spectrum F := by
  exact SpectralRecovery.masks_iff_spectrum E F hE hF hs ht hL hR ν hν B hp hq

theorem block_identification {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)
    (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (ν : ℝ) (hν : 0 < ν) (B : ℕ) (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ν w) : G.Identical H := by
  exact SpectralRecovery.Dated.block_identification G H hG hH ν hν B hp hq hz

theorem mask_event_ages {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)
    (H : Dated F) (hm : G.Mixing) (hn : H.Mixing)
    (ν : ℝ) (hν : 0 < ν) (B : ℕ) (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ν w) :
    G.HybridAge = H.HybridAge ∧ G.MergeAge = H.MergeAge := by
  exact SpectralRecovery.Dated.mask_event_ages G H hm hn ν hν B hp hq hz

theorem rescaled_edge_sample (ν : ℝ) (e : ExpEdge) (hν : 0 < ν) (k : ℕ) :
    (pieceFromEdge 1 (rescaledEdge ν e)).sample k =
      (pieceFromEdge ν e).sample k := by
  exact SpectralRecovery.Sequence.rescaled_edge_sample ν e hν k

theorem scale_mask {E : Type*} [Fintype E] (G : Dated E) {ν : ℝ}
    (hν : 0 < ν) (w : List Bool) :
    maskLaw (G.scale hν).hazard 1 w = maskLaw G.hazard ν w := by
  exact SpectralRecovery.Dated.scale_mask G hν w

theorem unknown_clock {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)
    (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (ν ω : ℝ) (hν : 0 < ν) (hω : 0 < ω) (B : ℕ)
    (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ω w) :
    (G.scale hν).Identical (H.scale hω) := by
  exact SpectralRecovery.Dated.unknown_clock G H hG hH ν ω hν hω B hp hq hz

theorem cross_profile (p s m r k a b : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hm : s < m) (hr : m < r) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    (∀ i, (crossProfile p s m r k a b i).Valid) ∧
    Onset (crossProfile p s m r k a b) s ∧
    (∫ t, profileDensity (crossProfile p s m r k a b) t) = 1 := by
  exact SpectralRecovery.cross_profile p s m r k a b hp hp' hm hr hk ha hb

theorem first_contact {E F : Type*} [Fintype E] [Fintype F]
    (P : E → ExpEdge) (Q : F → ExpEdge)
    (hP : ∀ i, (P i).Valid) (hQ : ∀ j, (Q j).Valid)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : Onset P s) (h₂ : Onset Q t)
    (ν : ℝ) (hν : 0 < ν) (L B : ℕ) (hB : 8*B*B ≤ L+1)
    (hE : Fintype.card E ≤ B) (hF : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = L →
      maskLaw (profileDensity P) ν w = maskLaw (profileDensity Q) ν w) :
    s = t := by
  exact SpectralRecovery.first_contact P Q hP hQ s t hs ht h₁ h₂ ν hν L B hB hE hF hz

theorem birth_embedding {E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)
    (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records) :
    ∃ f : E ↪ F, ∀ i, H.rate (f i) = G.rate i ∧ H.birth (f i) = G.birth i := by
  exact SpectralRecovery.Dated.birth_embedding G H hg he

theorem minimal_identification {E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)
    (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records)
    (hc : Fintype.card F ≤ Fintype.card E) : G.Identical H := by
  exact SpectralRecovery.Dated.minimal_identification G H hg he hc

theorem mixing_identification {E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)
    (hg : Trackable G.records) (hm : G.Mixing) (hn : H.Mixing)
    (hs : H.Reduced) (he : spectrum G.records = spectrum H.records) : G.Identical H := by
  exact SpectralRecovery.Dated.mixing_identification G H hg hm hn hs he

theorem mixing_block {E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)
    (hg : Trackable G.records) (hm : G.Mixing) (hn : H.Mixing)
    (hs : H.Reduced) (ν : ℝ) (hν : 0 < ν) (B : ℕ)
    (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ν w) : G.Identical H := by
  exact SpectralRecovery.Dated.mixing_block G H hg hm hn hs ν hν B hp hq hz

section
open SpectralRecovery.Funnel
theorem witnesses :
    check false false = true ∧ level false = 1 ∧
    check true true = true ∧ check true false = true ∧ level true = 3 := by
  exact SpectralRecovery.Funnel.witnesses
end

section
open SpectralRecovery.Funnel
theorem common_collapse {X : Type*} (K : ℝ → X → X) (hk : SemigroupLaw K) (evaluate : X → ℝ)
    (F : Bool → X) (T : Bool → ℝ) (R : Route) (u : ℝ) (hu : 0 ≤ u)
    (ht : R.clock T u) :
    R.common K evaluate F (K u) =
      R.prob true * evaluate (K (T true) (F true)) +
      R.prob false * evaluate (K (T false) (F false)) := by
  exact SpectralRecovery.Funnel.common_collapse K hk evaluate F T R u hu ht
end

section
open SpectralRecovery.Funnel
theorem common_examples {X : Type*} (K : ℝ → X → X) (hk : SemigroupLaw K) (evaluate : X → ℝ)
    (F : Bool → X) (γ p : ℝ) :
    (pulse γ p).common K evaluate F (K 0) = (simple γ).common K evaluate F (K 0) ∧
    (extended γ p).common K evaluate F (K 0) = (simple γ).common K evaluate F (K 0) := by
  exact SpectralRecovery.Funnel.common_examples K hk evaluate F γ p
end

section
open SpectralRecovery.Funnel
theorem pulse_all_samples (γ p : ℝ) (n : ℕ) (F : List Bool → ℝ) :
    (pulse γ p).independent n F = (simple γ).independent n F := by
  exact SpectralRecovery.Funnel.pulse_all_samples γ p n F
end

section
open SpectralRecovery.Switch
theorem graph_checks :
    check false = true ∧ check true = true ∧ twins false = true ∧ twins true = false ∧
    certificate false = true ∧ certificate true = true ∧
    (∀ g : Bool, ∀ i : Lane, routeWeight g i = 1/6) := by
  exact SpectralRecovery.Switch.graph_checks
end

section
open SpectralRecovery.Switch
theorem pair_indistinguishable (f : (Bool × Bool) × List Bool → ℝ) :
    recordsLaw false f = recordsLaw true f := by
  exact SpectralRecovery.Switch.pair_indistinguishable f
end

section
open SpectralRecovery.Switch
theorem triple_distinguishable (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    survival true r < survival false r := by
  exact SpectralRecovery.Switch.triple_distinguishable r hr hr'
end

theorem triple_contrast {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y Z : Contrast Ω) (U V W : Contrast Ψ) (q : ℝ)
    (hm : ∀ a b c, scoreTest μ X Y Z a b c = scoreTest ν U V W a b c) :
    tailTest μ X Y Z q = tailTest ν U V W q := by
  exact SpectralRecovery.triple_contrast μ ν X Y Z U V W q hm

theorem linked_triple {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y Z : Contrast Ω) (U V W : Contrast Ψ) (q r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hg : tailTest μ X Y Z q = Switch.survival false r)
    (hh : tailTest ν U V W q = Switch.survival true r) :
    ∃ a b c, scoreTest μ X Y Z a b c ≠ scoreTest ν U V W a b c := by
  exact SpectralRecovery.linked_triple μ ν X Y Z U V W q r hr hr' hg hh

theorem rate_drop (κ n other u v : ℝ) (hk : 0 < κ) (hn : 2 ≤ n) (hw : v ≤ u) :
    κ*((n-1)*(n-2)/2) + other + v < κ*(n*(n-1)/2) + other + u := by
  exact SpectralRecovery.Marked.rate_drop κ n other u v hk hn hw

theorem path_expansion {P : Finset ℝ} {f : ℝ → ℝ}
    (h : Path P f) : Expansion P f := by
  exact SpectralRecovery.Marked.path_expansion h

theorem axis_fractions {X R : Finset ℝ}
    {f : Sequence} (pos : ∀ r ∈ R, 0 < r) (h : Axis X R f) :
    Fractions X R f := by
  exact SpectralRecovery.Marked.axis_fractions pos h

theorem axis_identification {X Y R S : Finset ℝ} {f g : Sequence}
    (hr : ∀ r ∈ R, 0 < r) (hs : ∀ r ∈ S, 0 < r)
    (h : Axis X R f) (j : Axis Y S g)
    (init : ∀ k < (X ∪ Y).card * (R ∪ S).card, f k = g k) : f = g := by
  exact SpectralRecovery.Marked.axis_identification hr hs h j init

theorem grid_identification {ι : Type*} [Fintype ι]
    (F G : (ι → ℕ) → ℝ) (A H : ℕ) (hf : Histories A H F)
    (hg : Histories A H G)
    (grid : ∀ m, (∀ i, m i < (2*A)*(2*H)) → F m = G m) : F = G := by
  exact SpectralRecovery.Marked.grid_identification F G A H hf hg grid

theorem scores_iff_law {ι Ω Ψ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) :
    scores μ X = scores ν Y ↔
      μ.map (fun w i => (X i).z w) = ν.map (fun w i => (Y i).z w) := by
  exact SpectralRecovery.Marked.scores_iff_law μ ν X Y

theorem joint_identification {ι Ω Ψ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) (A H : ℕ)
    (hx : Histories A H (scores μ X)) (hy : Histories A H (scores ν Y)) :
    (∀ k, (∀ i, k i < (2*A)*(2*H)) → scores μ X k = scores ν Y k) ↔
      μ.map (fun w i => (X i).z w) = ν.map (fun w i => (Y i).z w) := by
  exact SpectralRecovery.Marked.joint_identification μ ν X Y A H hx hy

section
open SpectralRecovery.Switch
theorem site_score (a b c : ℝ) (i : Fin 4) : cherryScore a b c i = a^2*b*c := by
  exact SpectralRecovery.Switch.site_score a b c i
end

section
open SpectralRecovery.Switch
theorem mode_calendar : ∀ p : Triple, classCheck p = true := by
  exact SpectralRecovery.Switch.mode_calendar
end

section
open SpectralRecovery.Switch
theorem term_formula (k m : ℝ) (hk : 0 < k) (hm : 0 < m) (e l : ℕ) :
    term k m e l = base₃ k m *
    ((1-(decay k*decay m)^e) * ((decay m^l)^2+(decay m^12)^2)/2 +
      decay k^e * decay m^l * (decay m^12)^2) := by
  exact SpectralRecovery.Switch.term_formula k m hk hm e l
end

section
open SpectralRecovery.Switch
theorem one_site (k m : ℝ) (hk : 0 < k) (hm : 0 < m) (f : List ℕ → ℝ) :
    meanSite k m true f < meanSite k m false f := by
  exact SpectralRecovery.Switch.one_site k m hk hm f
end

section
open Finset SpectralRecovery.Packets
theorem box_coefficients {ι R S : Type*} [Fintype ι] [Fintype R] [Fintype S]
    (x : R → ι → ℝ) (c : R → ℝ)
    (y : S → ι → ℝ) (d : S → ℝ) (u a b : ι → ℝ) (hle : ∀ i, a i < b i)
    (h : BoxLaw a b (density x c) (density y d)) :
    coefficient x c u = coefficient y d u := by
  exact SpectralRecovery.Packets.box_coefficients x c y d u a b hle h
end

section
open Finset SpectralRecovery.Packets
theorem power_coefficients {ι R S : Type*} [Fintype ι] [Fintype R] [Fintype S]
    (x : R → ι → ℝ) (c : R → ℝ)
    (y : S → ι → ℝ) (d : S → ℝ) (u : ι → ℝ) (K : ℕ) (hk : 0 < K)
    (bound : ∀ i, (univ.image (fun r => x r i) ∪ univ.image (fun s => y s i)).card ≤ K)
    (eq : ∀ t : ι → ℕ, (∀ i, t i < K) → powers x c t = powers y d t) :
    coefficient x c u = coefficient y d u := by
  exact SpectralRecovery.Packets.power_coefficients x c y d u K hk bound eq
end

section
open Finset SpectralRecovery.Packets
theorem waiting_product (a b h : ℝ) (ls : List (ℝ × ℝ)) :
    waits a b h ls = Real.exp (h*a-lastHazard h ls*b) * decays h ls := by
  exact SpectralRecovery.Packets.waiting_product a b h ls
end

section
open Finset SpectralRecovery.Packets
theorem common_path {ι R S : Type} [Fintype ι] [Fintype R] [Fintype S]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i) (a b : ι → ℝ)
    (x : R → ι → ℝ) (c : R → ℝ) (y : S → ι → ℝ) (d : S → ℝ)
    (u : ι → ℝ) (hu : ∀ i, 0 < u i)
    (lo hi : ι → ℝ) (hab : ∀ i, lo i < hi i)
    (h : BoxLaw lo hi (pathLaw n a b x c) (pathLaw n a b y d)) :
    coefficient x c u = coefficient y d u := by
  exact SpectralRecovery.Packets.common_path n hn a b x c y d u hu lo hi hab h
end

section
open Finset SpectralRecovery.Packets
theorem packet_sizes (n m : ℕ) (hm : 0 < m) (h : 3*m ≤ n) :
    ∃ s : Fin m → ℕ, (∀ i, 3 ≤ s i) ∧ Nonempty (Fin n ≃ (Σ i, Fin (s i))) := by
  exact SpectralRecovery.Packets.packet_sizes n m hm h
end

section
open Finset SpectralRecovery.Packets
theorem adjacent_sizes (K d x y : ℕ) (hd : 0 < d) (hx : x < K) (hy : y < K) :
    3 ≤ 4^d*K+y ∧ 3*(4^d*K+y) ≤ 4^(d+1)*K+x ∧
    4^(d+1)*K+x ≤ (4^(d+1)+1)*K := by
  exact SpectralRecovery.Packets.adjacent_sizes K d x y hd hx hy
end

section
open Finset SpectralRecovery.Packets
theorem packet_order {P E : Type} [Fintype P] [Fintype E]
    (x : P → E) (a : E → P) (ha : ∀ e, x (a e) = e) (B : Batch P) :
    ∃ (_ : LinearOrder P) (r : E ≃ Fin (Fintype.card E)), B.Ordered (r ∘ x) (a ∘ r.symm) := by
  exact SpectralRecovery.Packets.packet_order x a ha B
end

section
open Finset SpectralRecovery.Packets
theorem load_classes {P F : Type} [Fintype P] [LinearOrder P] {n : ℕ} (B : Batch P)
    (x : P → Fin n) (a : Fin n → P) (y : P → F)
    (hx : B.Ordered x a) (h : B.load x = B.load y) :
    Function.Injective (fun b => y (a b)) ∧ ∀ i, y i = y (a (x i)) := by
  exact SpectralRecovery.Packets.Batch.load_classes B x a y hx h
end

section
open Finset SpectralRecovery.Packets
theorem slope_load {P E F : Type} [Fintype P] [LinearOrder P] (B : Batch P)
    (x : P → E) (y : P → F) (r t : P → ℝ)
    (hr : ∀ i, 0 < r i) (h : B.slope x r = B.slope y t) :
    r = t ∧ B.load x = B.load y := by
  exact SpectralRecovery.Packets.Batch.slope_load B x y r t hr h
end

section
open Finset SpectralRecovery.Packets
theorem selected_placements {E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E] {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)
    (y : P → F) :
    A.eligible H y ∧ A.slopes H y = A.slopes G A.atPop ↔
    ∃ f : Placement G H, f.val ∘ A.atPop = y := by
  exact SpectralRecovery.Packets.Plan.selected_placements A H y
end

section
open Finset SpectralRecovery.Packets
theorem trial_coefficient {E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E] [Fintype I] [Fintype F] {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)
    :
    coefficient (A.slopes H) (A.weight H) (A.slopes G A.atPop) =
    A.kernel G A.atPop * C.trials H n := by
  exact SpectralRecovery.Packets.Plan.trial_coefficient A H
end

section
open Finset SpectralRecovery.Packets
theorem observed_trials {E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E] [Fintype I] [Fintype F] {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)
    (h : A.Visible H) : C.trials G n = C.trials H n := by
  exact SpectralRecovery.Packets.Plan.observed_trials A H h
end

section
open Finset SpectralRecovery.Packets
theorem matched_transitions {E F I : Type} [Fintype E] [Fintype F] [Fintype I] {G : Layers E} (C : Cover G I) (H : Layers F)
    (K : ℕ) (L : I → ℕ) (hk : 0 < K)
    (bound : (Fintype.card E)^2 + (Fintype.card F)^2 ≤ K) (h : C.Observed H K L) :
    C.Carries H := by
  exact SpectralRecovery.Packets.Cover.matched_transitions C H K L hk bound h
end

section
open Finset SpectralRecovery.Packets
theorem recover_layers {E F I J : Type} [Fintype E] [Fintype F]
    [Fintype I] [Fintype J] (G : Layers E) (H : Layers F)
    (C : Cover G I) (D : Cover H J) (K : ℕ) (L : I → ℕ) (M : J → ℕ)
    (hk : 0 < K) (bound : (Fintype.card E)^2 + (Fintype.card F)^2 ≤ K)
    (h : C.Observed H K L) (j : D.Observed G K M) : Exact G H := by
  exact SpectralRecovery.Packets.recover_layers G H C D K L M hk bound h j
end

section
open Finset SpectralRecovery.Packets
theorem sequence_curves {ι J Ω Ψ : Type} [Fintype ι] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {R S : Type} [Fintype R] [Fintype S]
    (n : J → ℕ) (hn : ∀ i, 2 ≤ n i) (a b : J → ℝ)
    (x : R → J → ℝ) (c : R → ℝ) (y : S → J → ℝ) (d : S → ℝ)
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) (A H : ℕ)
    (hx : Histories A H (scores μ X)) (hy : Histories A H (scores ν Y))
    (obs : Reading ι J)
    (h₁ : obs.HasDensity (contrastLaw μ X) (pathLaw n a b x c))
    (h₂ : obs.HasDensity (contrastLaw ν Y) (pathLaw n a b y d))
    (grid : ∀ k, (∀ i, k i < (2*A)*(2*H)) → scores μ X k = scores ν Y k)
    (u : J → ℝ) (hu : ∀ i, 0 < u i) : coefficient x c u = coefficient y d u := by
  exact SpectralRecovery.Packets.sequence_curves n hn a b x c y d μ ν X Y A H hx hy obs h₁ h₂ grid u hu
end

section
open Finset SpectralRecovery.Packets
theorem sequence_layers {ι J Ω Ψ E F I : Type} [Fintype ι] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ψ] [Fintype E] [Fintype F]
    [Fintype I]
    (G : Layers E) (T : Layers F) (C : Cover G I) (D : Cover T J)
    (K : ℕ) (L : I → ℕ) (M : J → ℕ) (hk : 0 < K)
    (bound : (Fintype.card E)^2 + (Fintype.card F)^2 ≤ K)
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) (A H : ℕ)
    (hx : Histories A H (scores μ X)) (hy : Histories A H (scores ν Y))
    (h₁ : C.Design T K L (contrastLaw μ X) (contrastLaw ν Y))
    (h₂ : D.Design G K M (contrastLaw ν Y) (contrastLaw μ X))
    (grid : ∀ k, (∀ i, k i < (2*A)*(2*H)) → scores μ X k = scores ν Y k) :
    Exact G T := by
  exact SpectralRecovery.Packets.sequence_layers G T C D K L M hk bound μ ν X Y A H hx hy h₁ h₂ grid
end

end SpectralRecoveryChallenge
