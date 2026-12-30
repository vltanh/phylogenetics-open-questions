module

public import RateMoment.Witnesses

@[expose] public section

noncomputable section
open scoped BigOperators
open Set

namespace RateMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `thm:image` Exact nonnegative image for a moment cap. -/
theorem attainable_iff {M t c : ℝ} (hM : 1 ≤ M) :
    Attainable M t c ↔ 0 ≤ t ∧ Real.exp (-t) ≤ c ∧ c ≤ upperEnvelope M t := by
  constructor
  · rintro ⟨ht, n, μ, h2, hc⟩
    refine ⟨ht, ?_, ?_⟩
    · simpa [hc] using correlation_lower μ t
    · simpa [hc] using correlation_upper μ hM h2 ht
  · rintro ⟨ht, hlo, hup⟩
    obtain ⟨n, μ, hm, hc, _⟩ := interpolate unitLaw (spike M hM)
      (by simpa [unit_moment] using hM)
      (by rw [spike_moment])
      (by simpa [unit_correlation] using hlo)
      (by simpa [spike_correlation] using hup)
    exact ⟨ht, n, μ, hm, hc⟩

/-- `thm:image` Exact positive image for a moment cap. -/
theorem positive_attainable_iff {M t c : ℝ} (hM : 1 < M) (ht : 0 < t) :
    PositiveAttainable M t c ↔ Real.exp (-t) ≤ c ∧ c < upperEnvelope M t := by
  constructor
  · rintro ⟨_, n, μ, hp, h2, hc⟩
    constructor
    · simpa [hc] using correlation_lower μ t
    · simpa [hc] using correlation_upper_strict μ hp hM h2 ht
  · rintro ⟨hlo, hup⟩
    obtain ⟨a, ha0, ha1, ha⟩ := positive_approaches_upper hM hup
    let ν := positiveSpike M a hM ha0 ha1
    obtain ⟨n, μ, hm, hc, hp⟩ := interpolate unitLaw ν
      (by simpa [unit_moment] using hM.le)
      (by dsimp [ν]; rw [positiveSpike_moment])
      (by simpa [unit_correlation] using hlo) ha.le
    exact ⟨ht.le, n, μ, hp unit_positive (positiveSpike_positive hM ha0 ha1), hm, hc⟩

/-- `thm:image` Unit second-moment cap forces the lower endpoint. -/
theorem moment_one_iff {t c : ℝ} :
    Attainable 1 t c ↔ 0 ≤ t ∧ c = Real.exp (-t) := by
  rw [attainable_iff (by norm_num : (1 : ℝ) ≤ 1)]
  simp only [upperEnvelope, div_one, sub_self, zero_add, neg_mul, one_mul]
  constructor
  · rintro ⟨ht, hlo, hup⟩; exact ⟨ht, le_antisymm hup hlo⟩
  · rintro ⟨ht, rfl⟩; exact ⟨ht, le_rfl, le_rfl⟩

lemma exp_lower_iff {t c : ℝ} (hc : 0 < c) :
    Real.exp (-t) ≤ c ↔ -Real.log c ≤ t := by
  rw [← Real.le_log_iff_exp_le hc]
  constructor <;> intro h <;> linarith

lemma upper_constraint_iff {M t c : ℝ} (hM : 0 < M) :
    c ≤ upperEnvelope M t ↔ 1 - M * (1 - c) ≤ Real.exp (-M * t) := by
  have heq : M * upperEnvelope M t = M - 1 + Real.exp (-M * t) := by
    unfold upperEnvelope
    field_simp [hM.ne']
  rw [← mul_le_mul_iff_right₀ hM, heq]
  constructor <;> intro h <;> nlinarith

lemma exp_upper_iff {M t z : ℝ} (hM : 0 < M) (hz : 0 < z) :
    z ≤ Real.exp (-M * t) ↔ t ≤ -Real.log z / M := by
  rw [← Real.log_le_iff_le_exp hz, le_div_iff₀ hM]
  constructor <;> intro h <;> nlinarith

/-- `thm:times` Closed or unbounded length interval. -/
theorem length_region_iff {M t c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c < 1) :
    Attainable M t c ↔
      -Real.log c ≤ t ∧ (1 - M * (1 - c) ≤ 0 ∨
        t ≤ -Real.log (1 - M * (1 - c)) / M) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlog : Real.log c < 0 := Real.log_neg hc hc1
  rw [attainable_iff hM, exp_lower_iff hc, upper_constraint_iff hMpos]
  constructor
  · rintro ⟨_, hlo, hup⟩
    refine ⟨hlo, ?_⟩
    by_cases hz : 1 - M * (1 - c) ≤ 0
    · exact Or.inl hz
    · exact Or.inr ((exp_upper_iff hMpos (lt_of_not_ge hz)).1 hup)
  · rintro ⟨hlo, hup⟩
    refine ⟨by linarith, hlo, ?_⟩
    rcases hup with hz | ht
    · exact hz.trans (Real.exp_nonneg _)
    · by_cases hz : 1 - M * (1 - c) ≤ 0
      · exact hz.trans (Real.exp_nonneg _)
      · exact (exp_upper_iff hMpos (lt_of_not_ge hz)).2 ht

/-- `thm:noise` Exact observation-error certificate. -/
theorem noisy_attainable_iff {M t y ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    NoisyAttainable M t y ε ↔
      0 ≤ t ∧ Real.exp (-t) ≤ y + ε ∧ y - ε ≤ upperEnvelope M t := by
  constructor
  · rintro ⟨ht, n, μ, hm, he⟩
    obtain ⟨hl, hu⟩ := abs_le.mp he
    have hlow := correlation_lower μ t
    have hupp := correlation_upper μ hM hm ht
    exact ⟨ht, by linarith, by linarith⟩
  · rintro ⟨ht, hlo, hup⟩
    let c : ℝ := max (Real.exp (-t)) (y - ε)
    have hexp : Real.exp (-t) ≤ upperEnvelope M t := by
      simpa [unit_correlation] using
        correlation_upper unitLaw hM (by simpa [unit_moment] using hM) ht
    have hc1 : Real.exp (-t) ≤ c := le_max_left _ _
    have hc2 : c ≤ upperEnvelope M t := max_le hexp hup
    have hcy1 : y - ε ≤ c := le_max_right _ _
    have hcy2 : c ≤ y + ε := max_le hlo (by linarith)
    obtain ⟨_, n, μ, hm, hmc⟩ := (attainable_iff hM).2 ⟨ht, hc1, hc2⟩
    refine ⟨ht, n, μ, hm, ?_⟩
    rw [hmc]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `thm:image` Feasibility persists under a larger cap. -/
theorem attainable_mono {M N t c : ℝ} (hMN : M ≤ N)
    (h : Attainable M t c) : Attainable N t c := by
  obtain ⟨ht, n, μ, hm, hc⟩ := h
  exact ⟨ht, n, μ, hm.trans hMN, hc⟩

/-- `thm:conditioning` The maximal local inverse condition is attained. -/
theorem optimal_local_condition {M T : ℝ} (hM : 1 ≤ M) (hT : 0 ≤ T) :
    IsGreatest {C : ℝ | ∃ (n : ℕ) (μ : RateLaw (Fin n)),
      secondMoment μ ≤ M ∧ C = 1 / tiltedSlope μ T} (Real.exp (M * T)) := by
  have hexp : Real.exp (M * T) * Real.exp (-M * T) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  constructor
  · refine ⟨2, spike M hM, ?_, ?_⟩
    · rw [spike_moment]
    · rw [spike_slope]
      apply (eq_div_iff (ne_of_gt (Real.exp_pos _))).2
      exact hexp
  · rintro C ⟨n, μ, hm, rfl⟩
    have hl := slope_lower μ hm hT
    have hp : 0 < tiltedSlope μ T := (Real.exp_pos _).trans_le hl
    apply (div_le_iff₀ hp).2
    calc
      1 = Real.exp (M * T) * Real.exp (-M * T) := hexp.symm
      _ ≤ Real.exp (M * T) * tiltedSlope μ T :=
        mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)

/-- `cor:error` Separate model and observation errors. -/
theorem inverse_error_with_law_mismatch (μ : RateLaw ι) (ν : RateLaw κ)
    {M T s t ε η : ℝ} (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hlaw : |correlation μ s - correlation ν s| ≤ η)
    (hobs : |correlation ν s - correlation μ t| ≤ ε) :
    |s - t| ≤ Real.exp (M * T) * (η + ε) := by
  have hsum : |correlation μ s - correlation μ t| ≤ η + ε := by
    calc
      _ = |(correlation μ s - correlation ν s) + (correlation ν s - correlation μ t)| := by
        congr 1; ring
      _ ≤ |correlation μ s - correlation ν s| + |correlation ν s - correlation μ t| :=
        abs_add_le _ _
      _ ≤ η + ε := add_le_add hlaw hobs
  exact (inverse_error_bound μ hM h2 hs ht).trans
    (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _))

/-- `prop:binary` The binary observation probabilities recover the contrast. -/
theorem binary_contrast_valid (μ : RateLaw ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sameProbability μ t ∧ 0 ≤ differentProbability μ t ∧
      sameProbability μ t + differentProbability μ t = 1 ∧
      sameProbability μ t - differentProbability μ t = correlation μ t := by
  have hp := (Real.exp_pos (-t)).trans_le (correlation_lower μ t)
  have hu := correlation_le_one μ ht
  dsimp [sameProbability, differentProbability]
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> ring

/-- `prop:nonuniform` The mean alone gives no uniform inverse bound. -/
theorem arbitrarily_close_readouts {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (μ : RateLaw (Fin n)), |correlation μ 1 - correlation μ 2| < ε := by
  let M : ℝ := max 1 (2 / ε)
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlarge : 2 / ε ≤ M := le_max_right _ _
  have hinv : 1 / M < ε := by
    apply (div_lt_iff₀ hMpos).2
    have h := (div_le_iff₀ hε).1 hlarge
    nlinarith
  let μ := spike M hM
  have hbase : ∀ u : ℝ, 1 - 1 / M ≤ correlation μ u := by
    intro u
    rw [spike_correlation]
    dsimp [upperEnvelope]
    have hnonneg := div_nonneg (Real.exp_nonneg (-M * u)) hMpos.le
    linarith
  have hu1 := correlation_le_one μ (by norm_num : (0 : ℝ) ≤ 1)
  have hu2 := correlation_le_one μ (by norm_num : (0 : ℝ) ≤ 2)
  have hlo1 := hbase 1
  have hlo2 := hbase 2
  have hdiff : |correlation μ 1 - correlation μ 2| ≤ 1 / M :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨2, μ, hdiff.trans_lt hinv⟩

end RateMoment
