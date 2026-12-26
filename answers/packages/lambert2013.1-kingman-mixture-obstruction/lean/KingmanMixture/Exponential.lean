import KingmanMixture.Independence

/-! One-dimensional exponential-law instantiation. Moment evaluation uses normalized
Gamma densities, so it relies on Mathlib's existing Gamma normalization theorem. -/

namespace KingmanMixture

open MeasureTheory ProbabilityTheory

lemma integral_gamma_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaMeasure a r) = ∫ x, gammaPDFReal a r x * g x := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF a r)
    ((measurable_gammaPDFReal a r).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) g]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul])

lemma integrable_gamma_density_iff (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    Integrable g (gammaMeasure a r) ↔ Integrable (fun x => gammaPDFReal a r x * g x) := by
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' (f := gammaPDF a r)
    ((measurable_gammaPDFReal a r).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have heq : (fun x => (gammaPDF a r x).toReal • g x) =
      (fun x => gammaPDFReal a r x * g x) := by
    funext x
    simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
  rw [heq]

lemma gamma_density_integrable (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  have h := (integrable_gamma_density_iff a r ha hr (fun _ => 1)).mp
    (integrable_const (1 : ℝ))
  simpa only [mul_one] using h

lemma gamma_density_integral_one (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ x, gammaPDFReal a r x) = 1 := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  have h : (∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure a r) = 1 := by simp
  rw [integral_gamma_density a r ha hr] at h
  simpa only [mul_one] using h

lemma exponential_first_density (r : ℝ) (hr : 0 < r) (x : ℝ) :
    gammaPDFReal 1 r x * x = (1 / r) * gammaPDFReal 2 r x := by
  unfold gammaPDFReal
  split_ifs with hx
  · norm_num [Real.rpow_ofNat]
    field_simp [ne_of_gt hr]
  · simp

lemma exponential_second_density (r : ℝ) (hr : 0 < r) (x : ℝ) :
    gammaPDFReal 1 r x * x ^ 2 = (2 / r ^ 2) * gammaPDFReal 3 r x := by
  unfold gammaPDFReal
  split_ifs with hx
  · norm_num [Real.rpow_ofNat]
    field_simp [ne_of_gt hr]
  · simp

/-- Actual Mathlib exponential measures have the required first two moments and
integrability; no exponential-moment assumptions are used in this theorem. -/
theorem exponential_first_two_moments (r : ℝ) (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) ∧
    Integrable (fun x : ℝ => x ^ 2) (expMeasure r) ∧
    (∫ x, x ∂expMeasure r) = 1 / r ∧
    (∫ x, x ^ 2 ∂expMeasure r) = 2 / r ^ 2 := by
  have h1 : (fun x => gammaPDFReal 1 r x * x) =
      (fun x => (1 / r) * gammaPDFReal 2 r x) := funext (exponential_first_density r hr)
  have h2 : (fun x => gammaPDFReal 1 r x * x ^ 2) =
      (fun x => (2 / r ^ 2) * gammaPDFReal 3 r x) := funext (exponential_second_density r hr)
  change Integrable (fun x : ℝ => x) (gammaMeasure 1 r) ∧
    Integrable (fun x : ℝ => x ^ 2) (gammaMeasure 1 r) ∧
    (∫ x, x ∂gammaMeasure 1 r) = 1 / r ∧
    (∫ x, x ^ 2 ∂gammaMeasure 1 r) = 2 / r ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integrable_gamma_density_iff 1 r (by norm_num) hr, h1]
    exact (gamma_density_integrable 2 r (by norm_num) hr).const_mul (1 / r)
  · rw [integrable_gamma_density_iff 1 r (by norm_num) hr, h2]
    exact (gamma_density_integrable 3 r (by norm_num) hr).const_mul (2 / r ^ 2)
  · rw [integral_gamma_density 1 r (by norm_num) hr, h1, integral_const_mul,
      gamma_density_integral_one 2 r (by norm_num) hr, mul_one]
  · rw [integral_gamma_density 1 r (by norm_num) hr, h2, integral_const_mul,
      gamma_density_integral_one 3 r (by norm_num) hr, mul_one]

lemma kingmanRate_pos (j : ℕ) : 0 < kingmanRate j := by unfold kingmanRate; positivity

lemma kingmanRate_reciprocal (k : ℕ) : 1 / kingmanRate (k + 1) = gapMean k := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  unfold kingmanRate gapMean
  push_cast
  norm_num only [add_assoc]
  field_simp [h2, h3]

/-- Law-level exponential instantiation of the general moment model. Fresh gaps are
independent of the older total; this is weaker than mutual independence of all gaps. -/
theorem exponential_gap_moment_conditions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ)
    (hlaw : ∀ j, HasLaw (W j) (expMeasure (kingmanRate j)) μ)
    (hind : ∀ k, IndepFun (W (k + 1)) (totalAge W k) μ) :
    WaitingMomentConditions μ W := by
  have hdata := fun j => exponential_first_two_moments (kingmanRate j) (kingmanRate_pos j)
  have hmean : ∀ j, (∫ ω, W j ω ∂μ) = 1 / kingmanRate j := by
    intro j
    rw [(hlaw j).integral_eq]
    exact (hdata j).2.2.1
  have hsecond : ∀ j, (∫ ω, (W j ω) ^ 2 ∂μ) = 2 / (kingmanRate j) ^ 2 := by
    intro j
    have h := (hlaw j).integral_comp
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    simpa only [Function.comp_apply, (hdata j).2.2.2] using h
  apply independent_gap_moment_conditions μ W
    (fun j => (hlaw j).integrable (hdata j).1)
    (fun j => (hlaw j).integrable_comp (hdata j).2.1) hind
  · simpa [kingmanRate] using hmean 0
  · simpa [kingmanRate] using hsecond 0
  · intro k
    rw [hmean, kingmanRate_reciprocal]
  · intro k
    rw [hsecond, ← kingmanRate_reciprocal]
    simp [div_pow, div_eq_mul_inv]

/-- Complete independent-exponential instantiation: only actual exponential laws and
Mathlib's mutual independence predicate are supplied. -/
theorem kingman_exponential_moment_conditions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ)
    (hlaw : ∀ j, HasLaw (W j) (expMeasure (kingmanRate j)) μ)
    (hind : iIndepFun W μ) : WaitingMomentConditions μ W := by
  exact exponential_gap_moment_conditions μ W hlaw
    (fresh_gap_independence μ W hind (fun j => (hlaw j).aemeasurable))

/-- The original independent-exponential model, with no assumed moment identities,
cannot match the first and pair-product moments of any iid mixture. -/
theorem no_mixed_iid_moments_of_exponential_gaps {Ω Λ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ)
    (hlaw : ∀ j, HasLaw (W j) (expMeasure (kingmanRate j)) μ)
    (hind : iIndepFun W μ)
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) (k : ℕ) :
    ¬ ((∫ t, f t ∂ν) = (∫ ω, meanStatistic W (k + 1) ω ∂μ) ∧
       (∫ t, (f t) ^ 2 ∂ν) = (∫ ω, pairStatistic W (k + 1) ω ∂μ)) := by
  exact no_mixed_iid_moments μ W (kingman_exponential_moment_conditions μ W hlaw hind)
    ν f hf hf2 k

end KingmanMixture
