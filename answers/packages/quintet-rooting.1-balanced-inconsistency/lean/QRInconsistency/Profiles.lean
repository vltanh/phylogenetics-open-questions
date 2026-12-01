import QRInconsistency.Scores

namespace QRInconsistency

open scoped BigOperators Topology

theorem profile_identities (x y z : ℝ) :
    massMiddle x y z - massRare x y z = x * y * z * (1 - y ^ 2) / 6 ∧
    massSecond x y z - massMiddle x y z = y * z * (1 - x) / 3 ∧
    massSide x y z - massMiddle x y z =
      x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 ∧
    massLeading x y z - massSide x y z = (1 - x) * (1 - 2 * y * z / 3) ∧
    massLeading x y z - massSecond x y z =
      (1 - x) * (1 - y * z) +
        x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 := by
  unfold massLeading massSide massSecond massMiddle massRare
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem profile_normalizes (x y z : ℝ) :
    massLeading x y z + 2 * massSecond x y z + 2 * massSide x y z +
      4 * massMiddle x y z + 6 * massRare x y z = 1 := by
  unfold massLeading massSide massSecond massMiddle massRare
  ring

theorem positive_profile (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 < massRare x y z ∧
      massRare x y z < massMiddle x y z ∧
      massMiddle x y z < massSecond x y z ∧
      massMiddle x y z < massSide x y z ∧
      massSecond x y z < massLeading x y z ∧
      massSide x y z < massLeading x y z := by
  have hids := profile_identities x y z
  have hx0 := hx.1
  have hy0 := hy.1
  have hz0 := hz.1
  have hxy : 0 < 1 - x := sub_pos.mpr hx.2
  have hyy : 0 < 1 - y := sub_pos.mpr hy.2
  have hzz : 0 < 1 - z := sub_pos.mpr hz.2
  have hysq : 0 < 1 - y ^ 2 := by
    have hh := mul_pos hyy (show 0 < 1 + y by linarith [hy.1])
    nlinarith
  have hyz : y * z < 1 := by
    have hh := mul_pos hyy hz.1
    nlinarith [hz.2]
  have hyz' : 0 < 1 - y * z := sub_pos.mpr hyz
  have hfactor : 0 < 2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2) := by
    have hnon : 0 ≤ z * (1 - y) ^ 2 * (y + 2) := by positivity
    linarith
  have hlead : 0 < 1 - 2 * y * z / 3 := by linarith
  have hr : 0 < massRare x y z := by unfold massRare; positivity
  have hmr : 0 < x * y * z * (1 - y ^ 2) / 6 := by positivity
  have hsm : 0 < y * z * (1 - x) / 3 := by positivity
  have hcm : 0 < x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 := by positivity
  have hac : 0 < (1 - x) * (1 - 2 * y * z / 3) := mul_pos hxy hlead
  have hab : 0 < (1 - x) * (1 - y * z) +
      x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 := by positivity
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hids.1, hids.2.1,
    hids.2.2.1, hids.2.2.2.1, hids.2.2.2.2]

theorem law_normalizes (x y z : ℝ) : ∑ i : Fin 15, balancedLaw x y z i = 1 := by
  norm_num [Fin.sum_univ_succ, balancedLaw, leading, second, side, middle,
    massLeading, massSide, massSecond, massMiddle, massRare] <;> ring

theorem law_positive (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    ∀ i, 0 < balancedLaw x y z i := by
  have h := positive_profile x y z hx hy hz
  intro i
  fin_cases i <;> simp [balancedLaw, leading, second, side, middle] <;>
    linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

set_option maxHeartbeats 1600000 in
theorem law_strict_order (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    ∀ i j, level j < level i → balancedLaw x y z j < balancedLaw x y z i := by
  have h := positive_profile x y z hx hy hz
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [level, leading, second, side, middle] at hij <;>
    simp only [balancedLaw, leading, second, side, middle] <;>
    norm_num <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

theorem middle_lt_third (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    massMiddle x y z < 1 / 3 := by
  have h := positive_profile x y z hx hy hz
  have hn := profile_normalizes x y z
  linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

theorem ratio_gt_six (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    6 < riskRatio x y z := by
  have h := positive_profile x y z hx hy hz
  have hq : 0 < massMiddle x y z := lt_trans h.1 h.2.1
  unfold riskRatio
  rw [lt_div_iff₀ hq]
  linarith [h.2.2.1]

theorem ratio_fixed_half (x : ℝ) (hx : x ≠ 0) :
    riskRatio x (1 / 2) (1 / 2) = (80 + 22 * x) / (17 * x) := by
  unfold riskRatio massSecond massMiddle
  field_simp [hx] <;> ring

theorem ratio_family (t : ℝ) (ht : 0 < t) :
    0 < 1 / (t + 1) ∧ 1 / (t + 1) < 1 ∧
      riskRatio (1 / (t + 1)) (1 / 2) (1 / 2) = 6 + 80 * t / 17 := by
  have hp : 0 < t + 1 := by linarith
  have hn : t + 1 ≠ 0 := ne_of_gt hp
  have hx : 1 / (t + 1) ≠ 0 := div_ne_zero one_ne_zero hn
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ hp]
    linarith
  · rw [ratio_fixed_half _ hx]
    field_simp [hn] <;> ring

theorem perturbation_cone (p q e : ℝ) (he : 0 < e) :
    cone p p (q - e) (q - e) (q + e) (q + e) := by
  have hd : contrast p p (q - e) (q - e) (q + e) (q + e) = -4 * e := by
    unfold contrast
    ring
  unfold cone
  rw [hd, abs_of_nonpos (by linarith : -4 * e ≤ 0)]
  simp only [within, sub_self, abs_zero, add_zero]
  linarith

end QRInconsistency
