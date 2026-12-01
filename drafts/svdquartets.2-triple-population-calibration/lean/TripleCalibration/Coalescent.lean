import TripleCalibration.Defs

namespace TripleCalibration
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

theorem jc_row_sum (u : ℝ) (i : DNA) : ∑ j, jc u i j = 1 := by
  fin_cases i <;> norm_num [jc, Fin.sum_univ_succ] <;> ring

theorem jc_nonneg {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (i j : DNA) :
    0 ≤ jc u i j := by
  unfold jc
  split_ifs <;> linarith

theorem jc_eigen₁ (u : ℝ) (i : DNA) : ∑ j, jc u i j * chi₁ j = u * chi₁ i := by
  fin_cases i <;> norm_num [jc, chi₁, Fin.sum_univ_succ] <;> ring

theorem jc_eigen₂ (u : ℝ) (i : DNA) : ∑ j, jc u i j * chi₂ j = u * chi₂ i := by
  fin_cases i <;> norm_num [jc, chi₂, Fin.sum_univ_succ] <;> ring

theorem jc_eigen₃ (u : ℝ) (i : DNA) : ∑ j, jc u i j * chi₃ j = u * chi₃ i := by
  fin_cases i <;> norm_num [jc, chi₃, Fin.sum_univ_succ] <;> ring

/-- Direct verification in the ordinary JC pruning model, before integrating
over coalescent histories. The finite sums have no probability assumptions. -/
theorem gene_contrasts (u v w d : ℝ) :
    geneExpect u v w d (fun i j _ => pairContrast i j) = u * v ∧
    geneExpect u v w d (fun i _ k => pairContrast i k) = u * w * d ∧
    geneExpect u v w d thirdContrast = u * v * w * d := by
  constructor
  · norm_num [geneExpect, pairContrast, jc, Fin.sum_univ_succ] <;> ring
  constructor
  · norm_num [geneExpect, pairContrast, jc, Fin.sum_univ_succ] <;> ring
  · norm_num [geneExpect, thirdContrast, jc, Fin.sum_univ_succ] <;> ring

theorem jc_channel_pair (a b : ℝ) (i j : DNA) :
    (∑ x, jc a i x * ∑ y, jc b j y * pairContrast x y) =
      a * b * pairContrast i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairContrast, jc, Fin.sum_univ_succ] <;> ring

theorem jc_channel_third (a b c : ℝ) (i j k : DNA) :
    (∑ x, jc a i x * ∑ y, jc b j y * ∑ z, jc c k z * thirdContrast x y z) =
      a * b * c * thirdContrast i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [thirdContrast, jc, Fin.sum_univ_succ] <;> ring

theorem pattern_law_moments (p₀ p₁ p₂ p₄ : ℝ) :
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA, patternLaw p₀ p₁ p₂ p₄ i j k) =
      4*p₀ + 12*p₁ + 24*p₂ + 24*p₄ ∧
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA,
      patternLaw p₀ p₁ p₂ p₄ i j k * pairContrast i j) =
      4*p₀ + 12*p₁ - 8*p₂ - 8*p₄ ∧
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA,
      patternLaw p₀ p₁ p₂ p₄ i j k * pairContrast i k) =
      4*p₀ - 4*p₁ + 8*p₂ - 8*p₄ ∧
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA,
      patternLaw p₀ p₁ p₂ p₄ i j k * thirdContrast i j k) =
      4*p₀ - 4*p₁ - 8*p₂ + 8*p₄ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [patternLaw, pairContrast, thirdContrast, Fin.sum_univ_succ] <;> ring

theorem pattern_law_reconstruction (p₀ p₁ p₂ p₄ x z y : ℝ)
    (hn : 4*p₀ + 12*p₁ + 24*p₂ + 24*p₄ = 1)
    (hx : 4*p₀ + 12*p₁ - 8*p₂ - 8*p₄ = x)
    (hz : 4*p₀ - 4*p₁ + 8*p₂ - 8*p₄ = z)
    (hy : 4*p₀ - 4*p₁ - 8*p₂ + 8*p₄ = y) :
    patternLaw p₀ p₁ p₂ p₄ = recoveredLaw x z y := by
  have h₀ : p₀ = (1 + 3*x + 6*z + 6*y)/64 := by linarith
  have h₁ : p₁ = (1 + 3*x - 2*z - 2*y)/64 := by linarith
  have h₂ : p₂ = (1 - x + 2*z - 2*y)/64 := by linarith
  have h₄ : p₄ = (1 - x - 2*z + 2*y)/64 := by linarith
  simp only [recoveredLaw, h₀, h₁, h₂, h₄]

private theorem exponential_factor (c k z u : ℝ) :
    c * Real.exp (-c * u) * Real.exp (-(z + k * u)) =
      (c * Real.exp (-z)) * Real.exp (-(c + k) * u) := by
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

theorem waitMoment_eq {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (z : ℝ) :
    waitMoment c k z = Real.exp (-z) * c / (c + k) := by
  have hck : 0 < c + k := by linarith
  unfold waitMoment
  simp_rw [exponential_factor]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(c + k) < 0)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ne_of_gt hck]
  <;> ring

theorem truncatedWait_eq {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (z d : ℝ) :
    truncatedWait c k z d =
      Real.exp (-z) * c / (c + k) * (1 - Real.exp (-(c + k) * d)) := by
  have hck : c + k ≠ 0 := ne_of_gt (by linarith : 0 < c + k)
  unfold truncatedWait
  simp_rw [exponential_factor]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hck),
    integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp [hck]
  <;> ring

theorem coalescent_pair_formula {c : ℝ} (hc : 0 < c) (t : ℝ) :
    coalescentPair c t = Real.exp (-2 * t) * c / (c + 2) := by
  simpa [coalescentPair] using waitMoment_eq hc (by norm_num : (0 : ℝ) ≤ 2) (2 * t)

theorem coalescent_triple_formula {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    coalescentTriple c s t =
      Real.exp (-(s + 2 * t)) * c ^ 2 / ((c + 1) * (c + 2)) := by
  have hc1 : c + 1 ≠ 0 := ne_of_gt (by linarith : 0 < c + 1)
  have hc2 : c + 2 ≠ 0 := ne_of_gt (by linarith : 0 < c + 2)
  have hc3 : 3 * c + 3 ≠ 0 := ne_of_gt (by linarith : 0 < 3 * c + 3)
  have h3 : 0 < 3 * c := by positivity
  have early : (∫ u in (0 : ℝ)..(t - s), c * Real.exp (-c * u) *
      waitMoment c 2 (s + u + 2 * t)) =
      attenuation c * truncatedWait c 1 (s + 2 * t) (t - s) := by
    unfold truncatedWait
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [waitMoment_eq hc (by norm_num : (0 : ℝ) ≤ 2)]
    have he : s + u + 2 * t = s + 2 * t + 1 * u := by ring
    rw [he]
    unfold attenuation
    ring
  have late : (∫ u in Ioi (0 : ℝ), 3 * c * Real.exp (-(3 * c) * u) *
      waitMoment c 2 (3 * t + 3 * u)) =
      attenuation c * waitMoment (3 * c) 3 (3 * t) := by
    change (∫ u in Ioi (0 : ℝ), 3 * c * Real.exp (-(3 * c) * u) *
      waitMoment c 2 (3 * t + 3 * u)) = attenuation c *
      (∫ u in Ioi (0 : ℝ), 3 * c * Real.exp (-(3 * c) * u) *
        Real.exp (-(3 * t + 3 * u)))
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    rw [waitMoment_eq hc (by norm_num)]
    unfold attenuation
    ring
  have hexp : Real.exp (-c * (t - s)) * Real.exp (-(3 * t)) =
      Real.exp (-(s + 2 * t)) * Real.exp (-(c + 1) * (t - s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold coalescentTriple
  rw [early, late, truncatedWait_eq hc (by norm_num), waitMoment_eq h3 (by norm_num)]
  calc
    _ = attenuation c * Real.exp (-(s + 2 * t)) * c / (c + 1) *
          (1 - Real.exp (-(c + 1) * (t - s))) +
        attenuation c * (Real.exp (-c * (t - s)) * Real.exp (-(3 * t))) *
          c / (c + 1) := by field_simp [hc1, hc3] <;> ring
    _ = _ := by
      rw [hexp]
      unfold attenuation
      field_simp [hc1, hc2]
      <;> ring

theorem coalescent_algebraic_bridge {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    coalescentPair c s = pairMap (attenuation c) (Real.exp (-s)) ∧
    coalescentPair c t = pairMap (attenuation c) (Real.exp (-t)) ∧
    coalescentTriple c s t =
      thirdMap (attenuation c) (Real.exp (-s)) (Real.exp (-t)) := by
  have hc1 : c + 1 ≠ 0 := ne_of_gt (by linarith : 0 < c + 1)
  have hc2 : c + 2 ≠ 0 := ne_of_gt (by linarith : 0 < c + 2)
  have hp (r : ℝ) : Real.exp (-2 * r) = Real.exp (-r) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have ht : Real.exp (-(s + 2 * t)) = Real.exp (-s) * Real.exp (-t) ^ 2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  constructor
  · rw [coalescent_pair_formula hc, hp]
    unfold pairMap attenuation
    ring
  constructor
  · rw [coalescent_pair_formula hc, hp]
    unfold pairMap attenuation
    ring
  · rw [coalescent_triple_formula hc, ht]
    unfold thirdMap attenuation
    field_simp [hc1, hc2]
    <;> ring

end
end TripleCalibration
