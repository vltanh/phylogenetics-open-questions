import Mathlib

noncomputable section

open MeasureTheory Finset Filter
open scoped BigOperators Interval

namespace BestSupportChallenge

noncomputable def evidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ := ∫ s, L s ∂μ

noncomputable def supportMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ :=
  ∫ s, if L s = 0 then (0 : ℝ) else 1 ∂μ

noncomputable def reciprocalMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ :=
  ∫ s, (L s / evidence μ L) / L s ∂μ

noncomputable def harmonicTarget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ := (reciprocalMoment μ L)⁻¹

noncomputable def harmonicMean (N : ℕ) (values : ℕ → ℝ) : ℝ :=
  ((∑ i ∈ range N, (values i)⁻¹) / (N : ℝ))⁻¹

noncomputable def unnormalizedReciprocalSum (N : ℕ) (values : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, (values i)⁻¹)⁻¹

noncomputable def pairDensity (r age t : ℝ) : ℝ :=
  if age ≤ t then r * Real.exp (-r * (t - age)) else 0

noncomputable def coalescentDensity {n : ℕ} (r age : ℝ)
    (times : Fin n → ℝ) : ℝ := ∏ i, pairDensity r age (times i)

noncomputable def twoAtomEvidence {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) : ℝ :=
  p * coalescentDensity r a times + (1 - p) * coalescentDensity r b times

noncomputable def twoAtomPosterior {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) (older : Bool) : ℝ :=
  if older then
    (1 - p) * coalescentDensity r b times / twoAtomEvidence p r a b times
  else p * coalescentDensity r a times / twoAtomEvidence p r a b times

noncomputable def powerKernel (K : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  K * x ^ (-(n : ℤ))

noncomputable def cutEvidence (a K : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..1, powerKernel K n x

noncomputable def cutReciprocalMoment (a K : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..1, (powerKernel K n x / cutEvidence a K n) / powerKernel K n x

noncomputable def harmonicMass (m : ℕ) : ℝ :=
  ∑ k ∈ range m, 1 / ((k : ℝ) + 1)

noncomputable def geometricDensity (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range m, z ^ k

noncomputable def polynomialMass (m : ℕ) (b : ℝ) : ℝ :=
  ∫ z in 0..b, geometricDensity m z

noncomputable def minimumCDF (m : ℕ) (b : ℝ) : ℝ :=
  polynomialMass m b / harmonicMass m

/-- Integrating out the transformed divergence x from the uncorrected joint density.
Here m + 1 is the number of loci and z is the exponential of minus their minimum age. -/
noncomputable def distortedMinimumDensity (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in z..1,
    (((m : ℝ) + 1) * z ^ m / (1 - z)) * x ^ (-(m : ℤ) - 1)



/-- The cancellation is valid only on the positive-likelihood support. -/
theorem reciprocal_moment_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0) :
    reciprocalMoment μ L = supportMass μ L / evidence μ L := by
  unfold reciprocalMoment supportMass
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with s
  by_cases h : L s = 0
  · simp [h]
  · simp only [if_neg h]
    field_simp [h, hZ]

theorem harmonic_target_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0) :
    harmonicTarget μ L = evidence μ L / supportMass μ L := by
  unfold harmonicTarget
  rw [reciprocal_moment_support μ L hZ]
  simp

theorem support_correction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0)
    (hC : supportMass μ L ≠ 0) :
    supportMass μ L * harmonicTarget μ L = evidence μ L := by
  rw [harmonic_target_support μ L hZ]
  field_simp [hC]

theorem harmonic_exact_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0)
    (hC : supportMass μ L ≠ 0) :
    harmonicTarget μ L = evidence μ L ↔ supportMass μ L = 1 := by
  rw [harmonic_target_support μ L hZ]
  constructor
  · intro h
    have h' := (div_eq_iff hC).mp h
    apply (mul_left_cancel₀ hZ)
    simpa using h'.symm
  · intro h
    simp [h]

theorem odds_distortion (z₁ z₂ c₁ c₂ : ℝ)
    (hz₂ : z₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (z₁ / c₁) / (z₂ / c₂) = (z₁ / z₂) * (c₂ / c₁) := by
  field_simp [hz₂, hc₁, hc₂]

theorem odds_preserved_iff (z₁ z₂ c₁ c₂ : ℝ)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (z₁ / c₁) / (z₂ / c₂) = z₁ / z₂ ↔ c₁ = c₂ := by
  rw [odds_distortion z₁ z₂ c₁ c₂ hz₂ hc₁ hc₂]
  have hq : z₁ / z₂ ≠ 0 := div_ne_zero hz₁ hz₂
  constructor
  · intro h
    have h' : c₂ / c₁ = 1 := by
      apply (mul_left_cancel₀ hq)
      simpa using h
    exact ((div_eq_one_iff_eq hc₁).mp h').symm
  · intro h
    simp [h, hc₂]

theorem all_odds_preserved_iff {Γ : Type*} [Nonempty Γ] (z c : Γ → ℝ)
    (hz : ∀ g, z g ≠ 0) (hc : ∀ g, c g ≠ 0) :
    (∀ g h, (z g / c g) / (z h / c h) = z g / z h) ↔
      ∃ C : ℝ, ∀ g, c g = C := by
  constructor
  · intro h
    let g₀ : Γ := Classical.choice inferInstance
    refine ⟨c g₀, fun g => ?_⟩
    exact (odds_preserved_iff (z g) (z g₀) (c g) (c g₀)
      (hz g) (hz g₀) (hc g) (hc g₀)).mp (h g g₀)
  · rintro ⟨C, hC⟩ g h
    exact (odds_preserved_iff (z g) (z h) (c g) (c h)
      (hz g) (hz h) (hc g) (hc h)).mpr ((hC g).trans (hC h).symm)

theorem unequal_support_reverses_order (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (h : c₁ < c₂) :
    (c₁ + c₂) / 2 < c₂ ∧
      ((c₁ + c₂) / 2) / c₁ > c₂ / c₂ := by
  have hc₂ : c₂ ≠ 0 := ne_of_gt (lt_trans hc₁ h)
  constructor
  · linarith
  · rw [div_self hc₂]
    apply (lt_div_iff₀ hc₁).mpr
    linarith

theorem harmonic_mean_constant (N : ℕ) (c : ℝ) (hN : 0 < N) (hc : c ≠ 0) :
    harmonicMean N (fun _ => c) = c := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [harmonicMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hNr, hc]

theorem reciprocal_sum_constant (N : ℕ) (c : ℝ) (hN : 0 < N) (hc : c ≠ 0) :
    unnormalizedReciprocalSum N (fun _ => c) = c / N := by
  simp [unnormalizedReciprocalSum, div_eq_mul_inv, mul_comm]

theorem pair_density_pos (r age t : ℝ) (hr : 0 < r) (ht : age ≤ t) :
    0 < pairDensity r age t := by
  simpa [pairDensity, ht] using mul_pos hr (Real.exp_pos (-r * (t - age)))

theorem coalescent_density_pos {n : ℕ} (r age : ℝ) (times : Fin n → ℝ)
    (hr : 0 < r) (h : ∀ i, age ≤ times i) :
    0 < coalescentDensity r age times := by
  unfold coalescentDensity
  exact Finset.prod_pos (fun i _ => pair_density_pos r age (times i) hr (h i))

theorem coalescent_density_zero {n : ℕ} (r age : ℝ) (times : Fin n → ℝ)
    (i : Fin n) (h : times i < age) :
    coalescentDensity r age times = 0 := by
  unfold coalescentDensity
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [pairDensity, not_le.mpr h]

/-- A two-species MSC likelihood has a genuine compatibility region, for any locus count. -/
theorem two_atom_evidence {n : ℕ} (p r a b : ℝ) (times : Fin n → ℝ)
    (i : Fin n) (h : times i < b) :
    twoAtomEvidence p r a b times = p * coalescentDensity r a times := by
  simp [twoAtomEvidence, coalescent_density_zero r b times i h]

theorem two_atom_posterior {n : ℕ} (p r a b : ℝ) (times : Fin n → ℝ)
    (hp : 0 < p) (hr : 0 < r) (ha : ∀ i, a ≤ times i)
    (i : Fin n) (hb : times i < b) :
    twoAtomPosterior p r a b times false = 1 ∧
      twoAtomPosterior p r a b times true = 0 := by
  have hL := coalescent_density_pos r a times hr ha
  have hZ : p * coalescentDensity r a times ≠ 0 := ne_of_gt (mul_pos hp hL)
  simp [twoAtomPosterior, two_atom_evidence p r a b times i hb,
    coalescent_density_zero r b times i hb, hZ]

/-- N may be the realized output of any adaptive stopping rule. -/
theorem arbitrary_stopping_obstruction {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) (N : ℕ) (hp : 0 < p) (hr : 0 < r)
    (ha : ∀ i, a ≤ times i) (i : Fin n) (hb : times i < b) (hN : 0 < N) :
    harmonicMean N (fun _ => coalescentDensity r a times) /
      twoAtomEvidence p r a b times = p⁻¹ := by
  have hL := ne_of_gt (coalescent_density_pos r a times hr ha)
  rw [harmonic_mean_constant N _ hN hL, two_atom_evidence p r a b times i hb]
  field_simp [hL, ne_of_gt hp]

theorem arbitrary_error_factor {n : ℕ} (B r a b : ℝ)
    (times : Fin n → ℝ) (N : ℕ) (hB : 1 < B) (hr : 0 < r)
    (ha : ∀ i, a ≤ times i) (i : Fin n) (hb : times i < b) (hN : 0 < N) :
    harmonicMean N (fun _ => coalescentDensity r a times) /
      twoAtomEvidence B⁻¹ r a b times = B := by
  have hBp : 0 < B := lt_trans zero_lt_one hB
  simpa using arbitrary_stopping_obstruction B⁻¹ r a b times N
    (inv_pos.mpr hBp) hr ha i hb hN

/-- Even the entire law of the inner trace contains no information about p. -/
theorem identical_inner_traces {n : ℕ} (p q r a b : ℝ) (times : Fin n → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : ∀ i, a ≤ times i)
    (i : Fin n) (hb : times i < b) (older : Bool) :
    twoAtomPosterior p r a b times older = twoAtomPosterior q r a b times older := by
  have h₁ := two_atom_posterior p r a b times hp hr ha i hb
  have h₂ := two_atom_posterior q r a b times hq hr ha i hb
  cases older
  · exact h₁.1.trans h₂.1.symm
  · exact h₁.2.trans h₂.2.symm

theorem power_kernel_pos (K : ℝ) (n : ℕ) (x : ℝ) (hK : 0 < K) (hx : 0 < x) :
    0 < powerKernel K n x := by
  exact mul_pos hK (zpow_pos hx _)

theorem cut_evidence_pos (a K : ℝ) (n : ℕ) (ha : 0 < a)
    (ha₁ : a < 1) (hK : 0 < K) :
    0 < cutEvidence a K n := by
  have hc : ContinuousOn (powerKernel K n) (Set.Icc a 1) := by
    unfold powerKernel
    apply continuousOn_const.mul
    apply continuousOn_id.zpow₀
    intro x hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1))
  apply intervalIntegral.integral_pos ha₁ hc
  · intro x hx
    exact (power_kernel_pos K n x hK (lt_trans ha hx.1)).le
  · exact ⟨a, ⟨le_rfl, ha₁.le⟩, power_kernel_pos K n a hK ha⟩

theorem cut_reciprocal_moment (a K : ℝ) (n : ℕ) (ha : 0 < a)
    (ha₁ : a < 1) (hK : 0 < K) :
    cutReciprocalMoment a K n = (1 - a) / cutEvidence a K n := by
  have hZ := ne_of_gt (cut_evidence_pos a K n ha ha₁ hK)
  unfold cutReciprocalMoment
  calc
    (∫ x in a..1, (powerKernel K n x / cutEvidence a K n) / powerKernel K n x) =
        ∫ _ in a..1, 1 / cutEvidence a K n := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc a 1 := by simpa [Set.uIcc_of_le ha₁.le] using hx
      have hL := ne_of_gt (power_kernel_pos K n x hK (lt_of_lt_of_le ha hx'.1))
      field_simp [hZ, hL]
    _ = (1 - a) / cutEvidence a K n := by simp; ring

theorem continuous_bias_factor (a K : ℝ) (n : ℕ) (ha : 0 < a)
    (ha₁ : a < 1) (hK : 0 < K) :
    (cutReciprocalMoment a K n)⁻¹ / cutEvidence a K n = (1 - a)⁻¹ := by
  have hZ := ne_of_gt (cut_evidence_pos a K n ha ha₁ hK)
  have hC : 1 - a ≠ 0 := ne_of_gt (sub_pos.mpr ha₁)
  rw [cut_reciprocal_moment a K n ha ha₁ hK]
  field_simp [hZ, hC]

theorem continuous_arbitrary_factor (B K : ℝ) (n : ℕ) (hB : 1 < B) (hK : 0 < K) :
    (cutReciprocalMoment (1 - B⁻¹) K n)⁻¹ /
      cutEvidence (1 - B⁻¹) K n = B := by
  have hBp : 0 < B := lt_trans zero_lt_one hB
  have ha : 0 < 1 - B⁻¹ := sub_pos.mpr ((inv_lt_one₀ hBp).mpr hB)
  have ha₁ : 1 - B⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr hBp)
  rw [continuous_bias_factor (1 - B⁻¹) K n ha ha₁ hK]
  simp

theorem polynomial_mass_formula (m : ℕ) (b : ℝ) :
    polynomialMass m b = ∑ k ∈ range m, b ^ (k + 1) / ((k : ℝ) + 1) := by
  unfold polynomialMass geometricDensity
  rw [intervalIntegral.integral_finsetSum (f := fun k z => z ^ k)
    (fun k _ => (continuous_id.pow k).intervalIntegrable 0 b)]
  apply Finset.sum_congr rfl
  intro k hk
  simp [integral_pow, Nat.cast_add, Nat.cast_one]

theorem polynomial_mass_one (m : ℕ) : polynomialMass m 1 = harmonicMass m := by
  simp [polynomial_mass_formula, harmonicMass]

theorem harmonic_mass_pos (m : ℕ) (hm : 0 < m) : 0 < harmonicMass m := by
  unfold harmonicMass
  apply Finset.sum_pos'
  · intro k hk
    positivity
  · exact ⟨0, Finset.mem_range.mpr hm, by norm_num⟩

theorem minimum_cdf_formula (m : ℕ) (b : ℝ) :
    minimumCDF m b =
      (∑ k ∈ range m, b ^ (k + 1) / ((k : ℝ) + 1)) / harmonicMass m := by
  rw [minimumCDF, polynomial_mass_formula]

theorem minimum_cdf_one (m : ℕ) (hm : 0 < m) : minimumCDF m 1 = 1 := by
  rw [minimumCDF, polynomial_mass_one]
  exact div_self (ne_of_gt (harmonic_mass_pos m hm))

theorem minimum_cdf_nonneg (m : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    0 ≤ minimumCDF m b := by
  rw [minimum_cdf_formula]
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro k hk
    exact div_nonneg (pow_nonneg hb _) (by positivity)
  · unfold harmonicMass
    exact Finset.sum_nonneg (fun k _ => by positivity)

theorem polynomial_mass_bound (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) :
    polynomialMass m b ≤ b / (1 - b) := by
  have hd : 0 < 1 - b := sub_pos.mpr hb₁
  have hg : geometricDensity m b ≤ 1 / (1 - b) := by
    apply (le_div_iff₀ hd).mpr
    have h := geom_sum_mul_neg b m
    have hp := pow_nonneg hb m
    unfold geometricDensity
    linarith
  rw [polynomial_mass_formula]
  calc
    (∑ k ∈ range m, b ^ (k + 1) / ((k : ℝ) + 1)) ≤
        ∑ k ∈ range m, b ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hdpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      apply (div_le_iff₀ hdpos).mpr
      have hdge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      simpa using mul_le_mul_of_nonneg_left hdge (pow_nonneg hb (k + 1))
    _ = b * geometricDensity m b := by
      simp [geometricDensity, Finset.mul_sum, pow_succ, mul_comm]
    _ ≤ b * (1 / (1 - b)) := mul_le_mul_of_nonneg_left hg hb
    _ = b / (1 - b) := by ring

theorem minimum_cdf_bound (m : ℕ) (b : ℝ) (hm : 0 < m)
    (hb : 0 ≤ b) (hb₁ : b < 1) :
    minimumCDF m b ≤ (b / (1 - b)) / harmonicMass m := by
  exact div_le_div_of_nonneg_right (polynomial_mass_bound m b hb hb₁)
    (harmonic_mass_pos m hm).le

theorem minimum_cdf_tends_zero (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) :
    Filter.Tendsto (fun m : ℕ => minimumCDF m b) Filter.atTop (nhds 0) := by
  have hH : Filter.Tendsto harmonicMass Filter.atTop Filter.atTop := by
    unfold harmonicMass
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hlim : Filter.Tendsto (fun m : ℕ => (b / (1 - b)) / harmonicMass m)
      Filter.atTop (nhds 0) := Filter.Tendsto.div_atTop tendsto_const_nhds hH
  apply squeeze_zero' (Filter.Eventually.of_forall (fun m => minimum_cdf_nonneg m b hb)) _ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact minimum_cdf_bound m b (by omega) hb hb₁

theorem distorted_minimum_polynomial (m : ℕ) (z : ℝ) (hm : 0 < m)
    (hz : 0 < z) (hz₁ : z < 1) :
    distortedMinimumDensity m z = (((m : ℝ) + 1) / m) * geometricDensity m z := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hzp : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hz1 : 1 - z ≠ 0 := ne_of_gt (sub_pos.mpr hz₁)
  have hout : (0 : ℝ) ∉ Set.uIcc z 1 := by
    rw [Set.uIcc_of_le hz₁.le]
    intro h
    exact (not_le_of_gt hz) h.1
  have he : (-(m : ℤ) - 1) ≠ -1 := by omega
  have hi : (-(m : ℤ) - 1) + 1 = -(m : ℤ) := by ring
  unfold distortedMinimumDensity
  rw [intervalIntegral.integral_const_mul,
    integral_zpow (Or.inr ⟨he, hout⟩), hi]
  simp only [one_zpow, Int.cast_neg, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    sub_add_cancel, zpow_neg, zpow_natCast]
  have hg : geometricDensity m z * (1 - z) = 1 - z ^ m := by
    exact geom_sum_mul_neg z m
  have hge : geometricDensity m z = (1 - z ^ m) / (1 - z) :=
    (eq_div_iff hz1).mpr hg
  rw [hge]
  field_simp [hmR, hz1, hzp] <;> ring

theorem distorted_minimum_normalizer (m : ℕ) (hm : 0 < m) :
    (∫ z in (0 : ℝ)..1, distortedMinimumDensity m z) =
      (((m : ℝ) + 1) / m) * harmonicMass m := by
  calc
    (∫ z in (0 : ℝ)..1, distortedMinimumDensity m z) =
        ∫ z in (0 : ℝ)..1, (((m : ℝ) + 1) / m) * geometricDensity m z := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro z hz
      exact distorted_minimum_polynomial m z hm hz.1 hz.2
    _ = (((m : ℝ) + 1) / m) * harmonicMass m := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun t => (((m : ℝ) + 1) / m) * t) (polynomial_mass_one m)

end BestSupportChallenge
