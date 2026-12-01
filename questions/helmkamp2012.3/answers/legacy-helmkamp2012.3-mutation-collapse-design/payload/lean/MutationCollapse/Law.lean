import MutationCollapse.Defs

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory Finset

namespace MutationCollapse

lemma chance_continuous (b c lam : ℝ) (hlam : 0 ≤ lam) :
    Continuous (matchChance b c lam) := by
  exact continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hlam))

lemma chance_integrable (b c lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    IntervalIntegrable (fun u => (matchChance b c lam u) ^ k) volume 0 1 :=
  ((chance_continuous b c lam hlam).pow k).intervalIntegrable 0 1

lemma chance_bounds {b c lam : ℝ} (h : Valid b c lam) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ matchChance b c lam u ∧ matchChance b c lam u ≤ 1 := by
  have hr0 := Real.rpow_nonneg hu.1 lam
  have hr1 := Real.rpow_le_one hu.1 hu.2 h.2.2.2.le
  unfold matchChance
  constructor
  · exact add_nonneg h.1 (mul_nonneg h.2.1.le hr0)
  · have hcr := mul_le_mul_of_nonneg_left hr1 h.2.1.le
    linarith [h.2.2.1]

theorem exact_zero_law (b c lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    zeroProb b c lam k = momentSum b c lam k := by
  unfold zeroProb momentSum
  calc
    (∫ u in (0 : ℝ)..1, (matchChance b c lam u) ^ k) =
        ∫ u in (0 : ℝ)..1,
          ∑ j ∈ range (k + 1), coefficient b c k j * u ^ (lam * j) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu0 : 0 ≤ u := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hu).1
      rw [matchChance, add_comm b, add_pow]
      apply sum_congr rfl
      intro j hj
      rw [mul_pow, ← Real.rpow_mul_natCast hu0 lam j]
      unfold coefficient
      ring
    _ = ∑ j ∈ range (k + 1),
        ∫ u in (0 : ℝ)..1, coefficient b c k j * u ^ (lam * j) := by
      apply intervalIntegral.integral_finsetSum
      intro j hj
      exact (intervalIntegral.intervalIntegrable_rpow (Or.inl (by positivity))).const_mul _
    _ = ∑ j ∈ range (k + 1), coefficient b c k j / (1 + lam * j) := by
      apply sum_congr rfl
      intro j hj
      have hexp : 0 < lam * (j : ℝ) + 1 := by positivity
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_rpow (Or.inl (by positivity : -1 < lam * (j : ℝ)))]
      simp only [Real.one_rpow, Real.zero_rpow (ne_of_gt hexp), sub_zero]
      ring

theorem zero_law_zero (b c lam : ℝ) : zeroProb b c lam 0 = 1 := by
  simp [zeroProb]

theorem zero_law_one (b c lam : ℝ) (hlam : 0 ≤ lam) :
    zeroProb b c lam 1 = b + c / (1 + lam) := by
  rw [exact_zero_law b c lam hlam]
  norm_num [momentSum, coefficient, Finset.sum_range_succ]

theorem zero_law_bounds {b c lam : ℝ} (h : Valid b c lam) (k : ℕ) :
    0 ≤ zeroProb b c lam k ∧ zeroProb b c lam k ≤ 1 := by
  have hi := chance_integrable b c lam h.2.2.2.le k
  constructor
  · have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
      (by norm_num) (f := fun _ => (0 : ℝ)) (g := fun u => matchChance b c lam u ^ k)
      (continuous_const.intervalIntegrable 0 1) hi
      (fun u hu => pow_nonneg (chance_bounds h hu).1 k)
    simpa [zeroProb] using this
  · have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
      (by norm_num) hi (f := fun u => matchChance b c lam u ^ k)
      (g := fun _ => (1 : ℝ)) (continuous_const.intervalIntegrable 0 1)
      (fun u hu => pow_le_one₀ (chance_bounds h hu).1 (chance_bounds h hu).2)
    simpa [zeroProb] using this

theorem zero_law_antitone {b c lam : ℝ} (h : Valid b c lam) :
    Antitone (zeroProb b c lam) := by
  apply antitone_nat_of_succ_le
  intro k
  unfold zeroProb
  apply intervalIntegral.integral_mono_on (by norm_num)
    (chance_integrable b c lam h.2.2.2.le (k+1))
    (chance_integrable b c lam h.2.2.2.le k)
  intro u hu
  have hp := chance_bounds h hu
  rw [pow_succ]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hp.2 (pow_nonneg hp.1 k)

theorem zero_law_convex {b c lam : ℝ} (h : Valid b c lam) (k : ℕ) :
    zeroProb b c lam k - zeroProb b c lam (k+1) ≥
      zeroProb b c lam (k+1) - zeroProb b c lam (k+2) := by
  have hi0 := chance_integrable b c lam h.2.2.2.le k
  have hi1 := chance_integrable b c lam h.2.2.2.le (k+1)
  have hi2 := chance_integrable b c lam h.2.2.2.le (k+2)
  unfold zeroProb
  rw [← intervalIntegral.integral_sub hi0 hi1,
    ← intervalIntegral.integral_sub hi1 hi2]
  apply intervalIntegral.integral_mono_on (by norm_num) (hi1.sub hi2) (hi0.sub hi1)
  intro u hu
  have hp := chance_bounds h hu
  have hsq := mul_nonneg (pow_nonneg hp.1 k) (sq_nonneg (1-matchChance b c lam u))
  simp only [pow_succ] at *
  nlinarith

theorem survival_positive {b c lam : ℝ} (h : Valid b c lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < survive b c lam k := by
  have hq := zero_law_antitone h hk
  rw [zero_law_one b c lam h.2.2.2.le] at hq
  have hd : 0 < 1 + lam := by linarith [h.2.2.2]
  have hcl : 0 < c * lam := mul_pos h.2.1 h.2.2.2
  have hfrac : c / (1 + lam) < c := (div_lt_iff₀ hd).2 (by nlinarith [hcl])
  unfold survive
  linarith [h.2.2.1]

theorem survival_monotone {b c lam : ℝ} (h : Valid b c lam) :
    Monotone (survive b c lam) := by
  intro k l hkl
  unfold survive
  linarith [zero_law_antitone h hkl]

theorem gain_positive {b c lam : ℝ} (h : Valid b c lam) (j : ℕ) :
    0 < gain b c lam j := by
  exact div_pos (survival_positive h (by omega)) (survival_positive h (by omega))

theorem gain_antitone {b c lam : ℝ} (h : Valid b c lam) :
    Antitone (gain b c lam) := by
  apply antitone_nat_of_succ_le
  intro j
  have hs1 := survival_positive h (k := j+1) (by omega)
  have hs2 := survival_positive h (k := j+2) (by omega)
  have hm := survival_monotone h (show j+1 ≤ j+2 by omega)
  have hc := zero_law_convex h (j+1)
  have hdiff : 0 ≤ survive b c lam (j+2) - survive b c lam (j+1) := sub_nonneg.mpr hm
  have hconc : survive b c lam (j+3) - survive b c lam (j+2) ≤
      survive b c lam (j+2) - survive b c lam (j+1) := by
    simp only [Nat.add_assoc] at hc
    unfold survive
    linarith
  unfold gain
  simp only [Nat.add_assoc]
  apply (div_le_div_iff₀ hs2 hs1).2
  nlinarith [mul_nonneg hs1.le (sub_nonneg.mpr hconc), sq_nonneg
    (survive b c lam (j+2) - survive b c lam (j+1))]

end MutationCollapse
