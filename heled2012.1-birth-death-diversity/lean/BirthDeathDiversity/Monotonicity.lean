module

public import BirthDeathDiversity.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set
open scoped BigOperators

theorem birthDeathQuantile_zero {birth death : ℝ} (hb : 0 < birth) :
    birthDeathQuantile birth death 0 = 0 := by
  unfold birthDeathQuantile supercriticalQuantile criticalQuantile
  split_ifs <;> simp [ne_of_gt hb]

theorem quantile_hasDerivAt {birth death u : ℝ} (hb : 0 < birth)
    (hd : death ≤ birth) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt (birthDeathQuantile birth death)
      (1 / ((1 - u) * (birth - death * u))) u := by
  have hp : 0 < birth * (1 - u) := mul_pos hb (sub_pos.mpr hu1)
  have hnum : 0 < birth - death * u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hu0]
  have hfirst : HasDerivAt (fun v : ℝ => birth - death * v) (-death) u := by
    convert ((hasDerivAt_id u).const_mul death).const_sub birth using 1 <;> simp
  have hsecond : HasDerivAt (fun v : ℝ => birth * (1 - v)) (-birth) u := by
    simpa using ((hasDerivAt_id u).const_sub 1).const_mul birth
  have hb0 := ne_of_gt hb
  have hu0' := ne_of_gt (sub_pos.mpr hu1)
  have hnum0 := ne_of_gt hnum
  have hnum2 : birth - u * death ≠ 0 := by simpa [mul_comm] using hnum0
  unfold birthDeathQuantile
  split_ifs with heq
  · subst death
    unfold criticalQuantile
    convert (hasDerivAt_id u).div hsecond (ne_of_gt hp) using 1
    · rfl
    · simp only [id_eq]
      field_simp [hb0, hu0', hnum0, hnum2]
      <;> ring
  · have hrate : birth - death ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hratio : (birth - death * u) / (birth * (1 - u)) ≠ 0 :=
      ne_of_gt (div_pos hnum hp)
    unfold supercriticalQuantile
    convert ((hfirst.div hsecond (ne_of_gt hp)).log hratio).div_const (birth - death) using 1
    · simp only [Pi.div_apply]
      field_simp [hb0, hu0', hnum0, hnum2, hrate]
      <;> ring

theorem quantile_integral_representation {birth death u : ℝ} (hb : 0 < birth)
    (hd : death ≤ birth) (hu : u ∈ Ico (0 : ℝ) 1) :
    birthDeathQuantile birth death u =
      ∫ v in (0 : ℝ)..u, 1 / ((1 - v) * (birth - death * v)) := by
  have hder (v : ℝ) (hv : v ∈ Set.uIcc (0 : ℝ) u) :
      HasDerivAt (birthDeathQuantile birth death)
        (1 / ((1 - v) * (birth - death * v))) v := by
    rw [Set.uIcc_of_le hu.1] at hv
    exact quantile_hasDerivAt hb hd hv.1 (lt_of_le_of_lt hv.2 hu.2)
  have hc : ContinuousOn (fun v : ℝ => 1 / ((1 - v) * (birth - death * v)))
      (Set.uIcc (0 : ℝ) u) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro v hv
    rw [Set.uIcc_of_le hu.1] at hv
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu.2
    have hnum : 0 < birth - death * v := by
      have hprod := mul_pos hb (sub_pos.mpr hv1)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hv.1]
    exact ne_of_gt (mul_pos (sub_pos.mpr hv1) hnum)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable
  simpa [birthDeathQuantile_zero hb] using h.symm

theorem quantile_monotone_extinction {birth death₁ death₂ u : ℝ} (hb : 0 < birth)
    (h12 : death₁ ≤ death₂) (h2 : death₂ ≤ birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    birthDeathQuantile birth death₁ u ≤ birthDeathQuantile birth death₂ u := by
  have h1 := le_trans h12 h2
  rw [quantile_integral_representation hb h1 ⟨hu.1.le, hu.2⟩,
    quantile_integral_representation hb h2 ⟨hu.1.le, hu.2⟩]
  have hcont (d : ℝ) (hd : d ≤ birth) :
      IntervalIntegrable (fun v : ℝ => 1 / ((1 - v) * (birth - d * v))) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro v hv
    rw [Set.uIcc_of_le hu.1.le] at hv
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu.2
    have hnum : 0 < birth - d * v := by
      have hprod := mul_pos hb (sub_pos.mpr hv1)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hv.1]
    exact ne_of_gt (mul_pos (sub_pos.mpr hv1) hnum)
  apply intervalIntegral.integral_mono_on hu.1.le (hcont death₁ h1) (hcont death₂ h2)
  intro v hv
  have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu.2
  have hnum : 0 < birth - death₂ * v := by
    have hprod := mul_pos hb (sub_pos.mpr hv1)
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hv.1]
  apply one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hv1) hnum)
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr h12) hv.1])
    (sub_nonneg.mpr hv1.le)

theorem pair_laplace_antitone_extinction {n : ℕ}
    {birth death₁ death₂ s : ℝ} (hb : 0 < birth)
    (h12 : death₁ ≤ death₂) (h2 : death₂ ≤ birth) (hs : 0 ≤ s) :
    pairLaplace n birth death₂ s ≤ pairLaplace n birth death₁ s := by
  unfold pairLaplace
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
  have hk1 : 1 ≤ k := by omega
  apply mul_le_mul_of_nonneg_left _ (pairRankWeight_nonneg (by omega : 2 ≤ n) hk2)
  apply integral_mono_ae (laplace_kernel_integrable hk1 hb h2 hs)
    (laplace_kernel_integrable hk1 hb (le_trans h12 h2) hs)
  filter_upwards [beta_ae_unit_interval ((n - k : ℕ) + 1) k] with u hu
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (quantile_monotone_extinction hb h12 h2 hu)
    (neg_nonpos.mpr hs)

theorem asd_monotone_extinction {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ N s : ℝ} (hb : 0 < birth)
    (h12 : death₁ ≤ death₂) (h2 : death₂ ≤ birth) (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth death₁ N s ≤ birthDeathASD n birth death₂ N s := by
  rw [birth_death_asd_formula hn hb (le_trans h12 h2) hN hs,
    birth_death_asd_formula hn hb h2 hN hs]
  have h := div_le_div_of_nonneg_right (pair_laplace_antitone_extinction (n := n) hb h12 h2 hs)
    (by positivity : 0 ≤ 1 + s * N)
  linarith

end BirthDeathDiversity
