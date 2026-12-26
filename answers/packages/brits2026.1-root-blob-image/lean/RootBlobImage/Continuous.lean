import RootBlobImage.ContinuousDefs

/-! A stronger obstruction within the continuous-time K2P cone.
No limiting argument and no zero transition probability is used here. -/
namespace RootBlobImage

theorem squareGap_mul (a b : Channel) :
    squareGap (mul a b) = b.y * squareGap a + a.x ^ 2 * squareGap b := by
  simp only [squareGap, mul]
  ring

theorem squareGap_mul_nonneg (a b : Channel)
    (ha : 0 ≤ squareGap a) (hb : 0 ≤ squareGap b) :
    0 ≤ squareGap (mul a b) := by
  have hby : 0 ≤ b.y := by
    have hs := sq_nonneg b.x
    unfold squareGap at hb
    linarith
  rw [squareGap_mul]
  exact add_nonneg (mul_nonneg hby ha) (mul_nonneg (sq_nonneg a.x) hb)

theorem squareGap_blend (w : ℝ) (a b : Channel) :
    squareGap (blend w a b) = w * squareGap a + (1-w) * squareGap b +
      w * (1-w) * (a.x-b.x)^2 := by
  simp only [squareGap, blend]
  ring

theorem squareGap_blend_nonneg (w : ℝ) (a b : Channel)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : 0 ≤ squareGap a) (hb : 0 ≤ squareGap b) :
    0 ≤ squareGap (blend w a b) := by
  have hwc : 0 ≤ 1-w := sub_nonneg.mpr hw1
  rw [squareGap_blend]
  exact add_nonneg (add_nonneg (mul_nonneg hw ha) (mul_nonneg hwc hb))
    (mul_nonneg (mul_nonneg hw hwc) (sq_nonneg _))

theorem squareGap_blend_zero (w : ℝ) (a b : Channel)
    (hw : 0 < w) (hw1 : w < 1)
    (ha : 0 ≤ squareGap a) (hb : 0 ≤ squareGap b)
    (hz : squareGap (blend w a b) = 0) :
    squareGap a = 0 ∧ squareGap b = 0 ∧ a.x = b.x := by
  rw [squareGap_blend] at hz
  have hwa : 0 ≤ w * squareGap a := mul_nonneg (le_of_lt hw) ha
  have hwb : 0 ≤ (1-w) * squareGap b := mul_nonneg (by linarith) hb
  have hws : 0 ≤ w * (1-w) * (a.x-b.x)^2 :=
    mul_nonneg (mul_nonneg hw.le (by linarith)) (sq_nonneg _)
  have heqa : w * squareGap a = 0 := by linarith
  have heqb : (1-w) * squareGap b = 0 := by linarith
  have heqs : w * (1-w) * (a.x-b.x)^2 = 0 := by linarith
  have hprod : w * (1-w) ≠ 0 := ne_of_gt (mul_pos hw (by linarith))
  have hs : (a.x-b.x)^2 = 0 := (mul_eq_zero.mp heqs).resolve_left hprod
  exact ⟨(mul_eq_zero.mp heqa).resolve_left (ne_of_gt hw),
    (mul_eq_zero.mp heqb).resolve_left (by linarith), by nlinarith⟩

theorem continuous_path_gaps (b : Blob) (h : RateBlob b) :
    0 ≤ squareGap (pathUU b) ∧ 0 ≤ squareGap (pathUV b) ∧
    0 ≤ squareGap (pathVU b) ∧ 0 ≤ squareGap (pathVV b) := by
  rcases h with ⟨hrU, hrV, huL, hvL, huR, hvR, hoL, hoR⟩
  have hrU' : 0 ≤ squareGap b.rootU := sub_nonneg.mpr hrU
  have hrV' : 0 ≤ squareGap b.rootV := sub_nonneg.mpr hrV
  have huL' : 0 ≤ squareGap b.uL := sub_nonneg.mpr huL
  have hvL' : 0 ≤ squareGap b.vL := sub_nonneg.mpr hvL
  have huR' : 0 ≤ squareGap b.uR := sub_nonneg.mpr huR
  have hvR' : 0 ≤ squareGap b.vR := sub_nonneg.mpr hvR
  have hoL' : 0 ≤ squareGap b.outL := sub_nonneg.mpr hoL
  have hoR' : 0 ≤ squareGap b.outR := sub_nonneg.mpr hoR
  have ho := squareGap_mul_nonneg b.outL b.outR hoL' hoR'
  have hr := squareGap_mul_nonneg b.rootU b.rootV hrU' hrV'
  have hr' := squareGap_mul_nonneg b.rootV b.rootU hrV' hrU'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact squareGap_mul_nonneg _ _ ho (squareGap_mul_nonneg _ _ huL' huR')
  · exact squareGap_mul_nonneg _ _ ho
      (squareGap_mul_nonneg _ _ (squareGap_mul_nonneg _ _ huL' hr) hvR')
  · exact squareGap_mul_nonneg _ _ ho
      (squareGap_mul_nonneg _ _ (squareGap_mul_nonneg _ _ hvL' hr') huR')
  · exact squareGap_mul_nonneg _ _ ho (squareGap_mul_nonneg _ _ hvL' hvR')

/-- Root-arm attenuation makes the four retained-parent path values nonconstant. -/
theorem path_cross_strict (b : Blob) (h : Valid b) :
    (pathUV b).x * (pathVU b).x < (pathUU b).x * (pathVV b).x := by
  have hr0 : 0 < b.rootU.x * b.rootV.x := mul_pos h.rootU_adm.x_pos h.rootV_adm.x_pos
  have hr1 : b.rootU.x * b.rootV.x < 1 := by
    calc
      b.rootU.x * b.rootV.x < 1 * b.rootV.x :=
        mul_lt_mul_of_pos_right h.rootU_adm.x_lt h.rootV_adm.x_pos
      _ < 1 := by simpa using h.rootV_adm.x_lt
  have hs : (b.rootU.x * b.rootV.x)^2 < 1 := by nlinarith
  have hpos : 0 < (pathUU b).x * (pathVV b).x := by
    simp only [pathUU, pathVV, mul]
    exact mul_pos
      (mul_pos (mul_pos h.outL_adm.x_pos h.outR_adm.x_pos)
        (mul_pos h.uL_adm.x_pos h.uR_adm.x_pos))
      (mul_pos (mul_pos h.outL_adm.x_pos h.outR_adm.x_pos)
        (mul_pos h.vL_adm.x_pos h.vR_adm.x_pos))
  have hid : (pathUV b).x * (pathVU b).x =
      ((pathUU b).x * (pathVV b).x) * (b.rootU.x*b.rootV.x)^2 := by
    simp only [pathUU, pathUV, pathVU, pathVV, mul]
    ring
  rw [hid]
  nlinarith

/-- Every valid continuous-time K2P diamond lands strictly inside the rate cone. -/
theorem continuous_effective_gap_pos (b : Blob) (hv : Valid b)
    (hc : RateBlob b) : 0 < squareGap (effective b) := by
  obtain ⟨hUU, hUV, hVU, hVV⟩ := continuous_path_gaps b hc
  let u := blend b.rightWeight (pathUU b) (pathUV b)
  let v := blend b.rightWeight (pathVU b) (pathVV b)
  have hu : 0 ≤ squareGap u := squareGap_blend_nonneg _ _ _
    (le_of_lt hv.right_pos) (le_of_lt hv.right_lt) hUU hUV
  have hw : 0 ≤ squareGap v := squareGap_blend_nonneg _ _ _
    (le_of_lt hv.right_pos) (le_of_lt hv.right_lt) hVU hVV
  have hg : 0 ≤ squareGap (effective b) := squareGap_blend_nonneg _ _ _
    (le_of_lt hv.left_pos) (le_of_lt hv.left_lt) hu hw
  by_contra hn
  have hz : squareGap (blend b.leftWeight u v) = 0 := by
    change squareGap (effective b) = 0
    linarith
  obtain ⟨huz, hvz, huv⟩ := squareGap_blend_zero _ _ _ hv.left_pos hv.left_lt hu hw hz
  obtain ⟨_, _, hAB⟩ := squareGap_blend_zero _ _ _ hv.right_pos hv.right_lt hUU hUV huz
  obtain ⟨_, _, hCD⟩ := squareGap_blend_zero _ _ _ hv.right_pos hv.right_lt hVU hVV hvz
  have hAC : (pathUU b).x = (pathVU b).x := by
    change b.rightWeight * (pathUU b).x + (1-b.rightWeight) * (pathUV b).x =
      b.rightWeight * (pathVU b).x + (1-b.rightWeight) * (pathVV b).x at huv
    rw [hAB, hCD] at huv
    nlinarith
  have hcross := path_cross_strict b hv
  rw [← hAB, ← hCD, ← hAC] at hcross
  exact lt_irrefl _ hcross

theorem effective_rate_strict (b : Blob) (hv : Valid b) (hc : RateBlob b) :
    RateInterior (effective b) := by
  have h := continuous_effective_gap_pos b hv hc
  exact sub_pos.mp h

theorem continuous_boundary_strict : Strict continuousBoundary := by
  constructor
  · constructor <;> norm_num [continuousBoundary, p1, p2, p3]
  all_goals norm_num [continuousBoundary, p1, p2, p3]

theorem continuous_boundary_valid : ContinuousK2P continuousBoundary := by
  constructor
  · norm_num [InFamily, continuousBoundary]
  · norm_num [RateCompatible, continuousBoundary]

theorem continuous_boundary_not_effective (b : Blob) (hv : Valid b)
    (hc : RateBlob b) : effective b ≠ continuousBoundary := by
  intro he
  have h := continuous_effective_gap_pos b hv hc
  rw [he] at h
  norm_num [squareGap, continuousBoundary] at h

end RootBlobImage
