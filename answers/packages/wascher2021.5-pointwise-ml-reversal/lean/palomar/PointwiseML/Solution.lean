module

public import PointwiseML.Separation

@[expose] public section

open PointwiseML MeasureTheory Set

namespace PointwiseMLChallenge

theorem agreement_polynomial (a b c d e : ℝ) :
    agreement a b c d e = agreementPolynomial a b c d e := by
  exact PointwiseML.agreement_polynomial a b c d e

theorem agreement_positive {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < agreement a b c d e := by
  exact PointwiseML.agreement_positive ha hb hc hd he

theorem agreement_le_one {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he1 : e ≤ 1) :
    agreement a b c d e ≤ 1 := by
  exact PointwiseML.agreement_le_one ha hb hc hd he ha1 hb1 hc1 hd1 he1

theorem agreement_retention_bound {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he1 : e ≤ 1) :
    a * b * e * c * d ≤ agreement a b c d e := by
  exact PointwiseML.agreement_retention_bound ha hb hc hd he ha1 hb1 hc1 hd1 he1

theorem agreement_shift_polynomial (a b c d e r : ℝ) :
    agreement (r * a) (r * b) (r * c) (r * d) e =
      (1 + quadraticCoefficient a b c d e * r ^ 2 +
        cubicCoefficient a b c d e * r ^ 3 +
        quarticCoefficient a b c d e * r ^ 4) / 64 := by
  exact PointwiseML.agreement_shift_polynomial a b c d e r

theorem agreement_shift_lt {a b c d e r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hr1 : r < 1) :
    agreement (r * a) (r * b) (r * c) (r * d) e < agreement a b c d e := by
  exact PointwiseML.agreement_shift_lt ha hb hc hd he hr hr1

theorem constant_alignment_shift_lt {a b c d e r : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hr1 : r < 1) (hk : k ≠ 0) :
    constantAlignment (r * a) (r * b) (r * c) (r * d) e k <
      constantAlignment a b c d e k := by
  exact PointwiseML.constant_alignment_shift_lt ha hb hc hd he hr hr1 hk

theorem fidelity_shift (ν Δ t : ℝ) :
    Real.exp (-ν * (t + Δ)) = Real.exp (-ν * Δ) * Real.exp (-ν * t) := by
  exact PointwiseML.fidelity_shift ν Δ t

theorem fidelity_strict_range {ν Δ : ℝ} (hν : 0 < ν) (hΔ : 0 < Δ) :
    0 < Real.exp (-ν * Δ) ∧ Real.exp (-ν * Δ) < 1 := by
  exact PointwiseML.fidelity_strict_range hν hΔ

theorem physical_agreement_retention {ν a b c d e : ℝ}
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Real.exp (-ν * (a + b + c + d + e)) ≤
      agreement (Real.exp (-ν * a)) (Real.exp (-ν * b))
        (Real.exp (-ν * c)) (Real.exp (-ν * d)) (Real.exp (-ν * e)) := by
  exact PointwiseML.physical_agreement_retention hν ha hb hc hd he

theorem late_density_ratio (rate η T Δ t₁ t₂ t₃ : ℝ) :
    lateDensity rate η (T + Δ) t₁ t₂ t₃ =
      Real.exp (6 * rate * Δ) * lateDensity rate η T t₁ t₂ t₃ := by
  exact PointwiseML.late_density_ratio rate η T Δ t₁ t₂ t₃

theorem late_density_strict {rate η T Δ t₁ t₂ t₃ : ℝ}
    (hrate : 0 < rate) (hΔ : 0 < Δ) :
    lateDensity rate η T t₁ t₂ t₃ < lateDensity rate η (T + Δ) t₁ t₂ t₃ := by
  exact PointwiseML.late_density_strict hrate hΔ

theorem compatible_hazard_gap_positive {rate η Δ x y : ℝ}
    (hrate : 0 < rate) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mergers : Fin 3) : 0 < hazardGap rate η Δ mergers x y := by
  exact PointwiseML.compatible_hazard_gap_positive hrate hη hΔ hx hy mergers

theorem hazard_gap_identity (rate η Δ x y : ℝ) (mergers : Fin 3) :
    youngerExposure rate η Δ mergers x y - olderExposure rate η mergers x y =
      hazardGap rate η Δ mergers x y := by
  exact PointwiseML.hazard_gap_identity rate η Δ x y mergers

theorem compatible_density_ratio (rate η Δ x y c : ℝ) (mergers : Fin 3) :
    c * Real.exp (-olderExposure rate η mergers x y) =
      Real.exp (hazardGap rate η Δ mergers x y) *
        (c * Real.exp (-youngerExposure rate η Δ mergers x y)) := by
  exact PointwiseML.compatible_density_ratio rate η Δ x y c mergers

theorem compatible_density_strict {rate η Δ x y f : ℝ}
    (hrate : 0 < rate) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 < f) (mergers : Fin 3) :
    f < Real.exp (hazardGap rate η Δ mergers x y) * f := by
  exact PointwiseML.compatible_density_strict hrate hη hΔ hx hy hf mergers

theorem killed_chain_initial (rate : ℝ) :
    killed₀ rate 0 = 1 ∧ killed₁ rate 0 = 0 ∧ killed₂ rate 0 = 0 := by
  exact PointwiseML.killed_chain_initial rate

theorem killed_chain_derivatives (rate t : ℝ) :
    HasDerivAt (killed₀ rate) (-6 * rate * killed₀ rate t) t ∧
    HasDerivAt (killed₁ rate) (2 * rate * killed₀ rate t - 3 * rate * killed₁ rate t) t ∧
    HasDerivAt (killed₂ rate) (rate * killed₁ rate t - rate * killed₂ rate t) t := by
  exact PointwiseML.killed_chain_derivatives rate t

theorem killed_chain_unique (rate : ℝ) (p₀ p₁ p₂ : ℝ → ℝ)
    (hinit : p₀ 0 = 1 ∧ p₁ 0 = 0 ∧ p₂ 0 = 0)
    (h₀ : ∀ t, HasDerivAt p₀ (-6 * rate * p₀ t) t)
    (h₁ : ∀ t, HasDerivAt p₁ (2 * rate * p₀ t - 3 * rate * p₁ t) t)
    (h₂ : ∀ t, HasDerivAt p₂ (rate * p₁ t - rate * p₂ t) t) :
    p₀ = killed₀ rate ∧ p₁ = killed₁ rate ∧ p₂ = killed₂ rate := by
  exact PointwiseML.killed_chain_unique rate p₀ p₁ p₂ hinit h₀ h₁ h₂

theorem cherry_survival_expansion (rate t : ℝ) :
    cherrySurvival rate t =
      (1 / 5 : ℝ) * Real.exp (-rate * t) +
      (1 / 3 : ℝ) * Real.exp (-3 * rate * t) +
      (7 / 15 : ℝ) * Real.exp (-6 * rate * t) := by
  exact PointwiseML.cherry_survival_expansion rate t

theorem cherry_survival_lower {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t) :
    Real.exp (-6 * rate * t) ≤ cherrySurvival rate t := by
  exact PointwiseML.cherry_survival_lower hrate ht

theorem compatibility_mass_expansion (rate η Δ : ℝ) :
    compatibilityMass rate η Δ =
      (1 / 5 : ℝ) * Real.exp (3 * rate * η - 6 * rate * Δ) +
      (1 / 3 : ℝ) * Real.exp (rate * η - 6 * rate * Δ) +
      (7 / 15 : ℝ) * Real.exp (-2 * rate * η - 6 * rate * Δ) := by
  exact PointwiseML.compatibility_mass_expansion rate η Δ

theorem compatibility_mass_positive (rate η Δ : ℝ) : 0 < compatibilityMass rate η Δ := by
  exact PointwiseML.compatibility_mass_positive rate η Δ

theorem compatibility_mass_le_one {rate η Δ : ℝ}
    (hrate : 0 ≤ rate) (hη : 0 ≤ η) (hΔ : η ≤ Δ) :
    compatibilityMass rate η Δ ≤ 1 := by
  exact PointwiseML.compatibility_mass_le_one hrate hη hΔ

theorem gene_risk_late_lower {rate η Δ : ℝ} (m : ℕ)
    (hrate : 0 ≤ rate) (hη : 0 ≤ η) : lateMass rate η Δ m ≤ geneRisk rate η Δ m := by
  exact PointwiseML.gene_risk_late_lower m hrate hη

theorem post_root_length_exact {rate : ℝ} (hrate : rate ≠ 0) :
    postRootLengthBound rate = 11 / (3 * rate) := by
  exact PointwiseML.post_root_length_exact hrate

theorem smaller_post_root_bounds {rate : ℝ} (hrate : 0 < rate) :
    0 ≤ postRootLengthBound rate ∧ 2 / rate ≤ postRootLengthBound rate ∧
      3 / rate ≤ postRootLengthBound rate := by
  exact PointwiseML.smaller_post_root_bounds hrate

theorem exponential_tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure r).real (Set.Ioi t) = Real.exp (-r * t) := by
  exact PointwiseML.exponential_tail hr ht

theorem late_survival_product {rate η Δ : ℝ}
    (hrate : 0 < rate) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) :
    ((ProbabilityTheory.expMeasure rate).real (Set.Ioi η)) ^ 2 *
      (ProbabilityTheory.expMeasure (6 * rate)).real (Set.Ioi Δ) = lateMass rate η Δ 1 := by
  exact PointwiseML.late_survival_product hrate hη hΔ

theorem ml_error_is_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Set Ω) (f₀ f₁ : Ω → ℝ)
    (h₀ : ∀ x, 0 ≤ f₀ x)
    (hwin : ∀ x ∈ C, f₀ x < f₁ x)
    (hzero : ∀ x ∉ C, f₁ x = 0) :
    P.real {x | f₀ x < f₁ x} = P.real C := by
  exact PointwiseML.ml_error_is_support P C f₀ f₁ h₀ hwin hzero

theorem integral_strict_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f g : Ω → ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (hlt : ∀ x, f x < g x) :
    (∫ x, f x ∂P) < ∫ x, g x ∂P := by
  exact PointwiseML.integral_strict_of_pointwise P f g hf hg hlt

theorem integral_positive_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Integrable f P) (hpos : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂P := by
  exact PointwiseML.integral_positive_of_pointwise P f hf hpos

theorem constant_locus_likelihood_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b c d e : Ω → ℝ) {r : ℝ} {k : ℕ}
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (hc : ∀ x, 0 < c x)
    (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hr : 0 < r) (hr1 : r < 1) (hk : k ≠ 0)
    (hnew : Integrable (fun x => constantAlignment
      (r * a x) (r * b x) (r * c x) (r * d x) (e x) k) P)
    (hold : Integrable (fun x => constantAlignment (a x) (b x) (c x) (d x) (e x) k) P) :
    (∫ x, constantAlignment (r * a x) (r * b x) (r * c x) (r * d x) (e x) k ∂P) <
      ∫ x, constantAlignment (a x) (b x) (c x) (d x) (e x) k ∂P := by
  exact PointwiseML.constant_locus_likelihood_lt P a b c d e ha hb hc hd he hr hr1 hk hnew hold

theorem constant_multilocus_likelihood_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (younger older : ι → ℝ) (hpos : ∀ i, 0 < older i)
    (hlt : ∀ i, older i < younger i) :
    (∏ i, older i) < ∏ i, younger i := by
  exact PointwiseML.constant_multilocus_likelihood_lt younger older hpos hlt

theorem conditional_locus_failure_bound {ν L q : ℝ} (k : ℕ)
    (hretain : Real.exp (-ν * L) ≤ q) :
    1 - q ^ k ≤ ν * (k : ℝ) * L := by
  exact PointwiseML.conditional_locus_failure_bound k hretain

theorem physical_locus_failure_bound {ν a b c d e : ℝ} (k : ℕ)
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    1 - agreement (Real.exp (-ν * a)) (Real.exp (-ν * b))
      (Real.exp (-ν * c)) (Real.exp (-ν * d)) (Real.exp (-ν * e)) ^ k ≤
      ν * (k : ℝ) * (a + b + c + d + e) := by
  exact PointwiseML.physical_locus_failure_bound k hν ha hb hc hd he

theorem locus_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L q : Ω → ℝ) (ν : ℝ) (k : ℕ)
    (hL : Integrable L P) (hq : Integrable (fun x => q x ^ k) P)
    (hretain : ∀ x, Real.exp (-ν * L x) ≤ q x) :
    1 - (∫ x, q x ^ k ∂P) ≤ ν * (k : ℝ) * (∫ x, L x ∂P) := by
  exact PointwiseML.locus_failure_bound P L q ν k hL hq hretain

theorem product_failure_le_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
  exact PointwiseML.product_failure_le_sum s p hp hp1

theorem multilocus_failure_bound {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (k : ι → ℕ) {ν C : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hfailure : ∀ i ∈ s, 1 - p i ≤ ν * (k i : ℝ) * C) :
    1 - ∏ i ∈ s, p i ≤ ν * (∑ i ∈ s, (k i : ℝ)) * C := by
  exact PointwiseML.multilocus_failure_bound s p k hp hp1 hfailure

theorem ml_error_bound_by_nonconstant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω) (hC : MeasurableSet C)
    (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₁ x < f₀ x) :
    P.real {x | f₀ x ≤ f₁ x} ≤ 1 - P.real C := by
  exact PointwiseML.ml_error_bound_by_nonconstant P C hC f₀ f₁ hwin

theorem ml_error_zero_on_winning_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω) (hC : MeasurableSet C)
    (hfull : P.real C = 1) (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₀ x < f₁ x) :
    P.real {x | f₁ x ≤ f₀ x} = 0 := by
  exact PointwiseML.ml_error_zero_on_winning_support P C hC hfull f₀ f₁ hwin

theorem ml_error_lower_on_losing_constant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω)
    (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₁ x < f₀ x) :
    P.real C ≤ P.real {x | f₁ x < f₀ x} := by
  exact PointwiseML.ml_error_lower_on_losing_constant P C f₀ f₁ hwin

theorem witness_parameters {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S) :
    0 < witnessDuration ε m ∧ witnessDuration ε m < 1 ∧
      0 < witnessRate ε S := by
  exact PointwiseML.witness_parameters hε hε1 hm hS

theorem witness_sequence_bound {ε : ℝ} {S : ℕ} (hS : 0 < S) :
    witnessRate ε S * (S : ℝ) * totalLengthBound 1 1 = ε / 2 := by
  exact PointwiseML.witness_sequence_bound hS

theorem witness_gene_bound {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m := by
  exact PointwiseML.witness_gene_bound hε hm

theorem arbitrary_pointwise_separation {ε Rseq : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hseq : Rseq ≤ witnessRate ε S * (S : ℝ) * totalLengthBound 1 1) :
    0 < witnessDuration ε m ∧ witnessDuration ε m < 1 ∧
      0 < witnessRate ε S ∧
      1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m ∧
      Rseq < ε := by
  exact PointwiseML.arbitrary_pointwise_separation hε hε1 hm hS hseq

theorem witness_older_sequence_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S) :
    witnessRate ε S * (S : ℝ) *
      (totalLengthBound 1 1 + 4 * witnessDuration ε m) < ε := by
  exact PointwiseML.witness_older_sequence_bound hε hε1 hm hS

theorem arbitrary_risk_crossing {ε Rseq₀ Rseq₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hseq₀ : Rseq₀ ≤ witnessRate ε S * (S : ℝ) * totalLengthBound 1 1)
    (hseq₁ : 1 - witnessRate ε S * (S : ℝ) *
      (totalLengthBound 1 1 + 4 * witnessDuration ε m) ≤ Rseq₁) :
    1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m ∧
      Rseq₀ < ε ∧ 1 - ε < Rseq₁ := by
  exact PointwiseML.arbitrary_risk_crossing hε hε1 hm hS hseq₀ hseq₁

end PointwiseMLChallenge
