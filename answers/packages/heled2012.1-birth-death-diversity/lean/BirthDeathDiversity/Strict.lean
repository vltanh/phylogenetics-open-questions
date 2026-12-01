module

public import BirthDeathDiversity.Monotonicity

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set
open scoped BigOperators

theorem quantile_strict_extinction {birth death₁ death₂ u : ℝ} (hb : 0 < birth)
    (h12 : death₁ < death₂) (h2 : death₂ ≤ birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    birthDeathQuantile birth death₁ u < birthDeathQuantile birth death₂ u := by
  have h1 := le_trans h12.le h2
  rw [quantile_integral_representation hb h1 ⟨hu.1.le, hu.2⟩,
    quantile_integral_representation hb h2 ⟨hu.1.le, hu.2⟩]
  have hcont (d : ℝ) (hd : d ≤ birth) :
      ContinuousOn (fun v : ℝ => 1 / ((1 - v) * (birth - d * v))) (Icc 0 u) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro v hv
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu.2
    have hnum : 0 < birth - d * v := by
      have hprod := mul_pos hb (sub_pos.mpr hv1)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hv.1]
    exact ne_of_gt (mul_pos (sub_pos.mpr hv1) hnum)
  have hstrict (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1) :
      1 / ((1 - v) * (birth - death₁ * v)) <
      1 / ((1 - v) * (birth - death₂ * v)) := by
    have hnum : 0 < birth - death₂ * v := by
      have hprod := mul_pos hb (sub_pos.mpr hv1)
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) hv0.le]
    apply one_div_lt_one_div_of_lt (mul_pos (sub_pos.mpr hv1) hnum)
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hv1)
    nlinarith [mul_pos (sub_pos.mpr h12) hv0]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hu.1 (hcont death₁ h1) (hcont death₂ h2)
  · intro v hv
    exact (hstrict v hv.1 (lt_of_le_of_lt hv.2 hu.2)).le
  · exact ⟨u, ⟨hu.1.le, le_rfl⟩, hstrict u hu.1 hu.2⟩

theorem pair_laplace_strict_extinction {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ s : ℝ} (hb : 0 < birth)
    (h12 : death₁ < death₂) (h2 : death₂ ≤ birth) (hs : 0 < s) :
    pairLaplace n birth death₂ s < pairLaplace n birth death₁ s := by
  unfold pairLaplace
  apply Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  intro k hk
  obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
  have hk1 : 1 ≤ k := by omega
  apply mul_lt_mul_of_pos_left _ (pairRankWeight_pos hn hk2)
  letI := rankAgeMeasure_probability n k hk1
  have hlt : ∀ᵐ u ∂rankAgeMeasure n k,
      Real.exp (-s * birthDeathQuantile birth death₂ u) <
      Real.exp (-s * birthDeathQuantile birth death₁ u) := by
    filter_upwards [beta_ae_unit_interval ((n - k : ℕ) + 1) k] with u hu
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_neg_left (quantile_strict_extinction hb h12 h2 hu) (neg_neg_of_pos hs)
  have hf := laplace_kernel_integrable (n := n) hk1 hb h2 hs.le
  have hg := laplace_kernel_integrable (n := n) hk1 hb (le_trans h12.le h2) hs.le
  have hle := hlt.mono (fun _ h => h.le)
  have hmono := integral_mono_ae hf hg hle
  by_contra hnot
  have heq := le_antisymm hmono (le_of_not_gt hnot)
  have hae := (integral_eq_iff_of_ae_le hf hg hle).mp heq
  obtain ⟨u, hstrict, hequal⟩ := (hlt.and hae).exists
  exact hstrict.ne hequal

theorem asd_strict_extinction {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ N s : ℝ} (hb : 0 < birth)
    (h12 : death₁ < death₂) (h2 : death₂ ≤ birth) (hN : 0 < N) (hs : 0 < s) :
    birthDeathASD n birth death₁ N s < birthDeathASD n birth death₂ N s := by
  rw [birth_death_asd_formula hn hb (le_trans h12.le h2) hN hs.le,
    birth_death_asd_formula hn hb h2 hN hs.le]
  have h := div_lt_div_of_pos_right (pair_laplace_strict_extinction hn hb h12 h2 hs)
    (by positivity : 0 < 1 + s * N)
  linarith

theorem extinction_identifiable {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ N s : ℝ} (hb : 0 < birth)
    (h1 : death₁ ≤ birth) (h2 : death₂ ≤ birth) (hN : 0 < N) (hs : 0 < s)
    (heq : birthDeathASD n birth death₁ N s = birthDeathASD n birth death₂ N s) :
    death₁ = death₂ := by
  rcases lt_trichotomy death₁ death₂ with hlt | hequal | hgt
  · have h := asd_strict_extinction hn hb hlt h2 hN hs
    linarith
  · exact hequal
  · have h := asd_strict_extinction hn hb hgt h1 hN hs
    linarith

end BirthDeathDiversity
