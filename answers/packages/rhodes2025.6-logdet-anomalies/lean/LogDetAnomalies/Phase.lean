module

public import LogDetAnomalies.Defs

@[expose] public section

noncomputable section

namespace LogDetAnomalies

theorem routing_identity (p : Coefficients) (q alpha : ℝ) :
    sisterTransform p q alpha - crossTransform p q =
      contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q := by
  dsimp [sisterTransform, crossTransform, discordantRouting, contrast,
    endpoint0, endpoint1, curvature]
  ring

theorem square_decomposition {e0 e1 : ℝ} (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h q : ℝ) :
    contrast e0 e1 h q = ((1 - q) * Real.sqrt e0 - q * Real.sqrt e1) ^ 2 +
      q * (1 - q) * (threshold e0 e1 - h) := by
  have h0 := Real.sq_sqrt he0
  have h1 := Real.sq_sqrt he1
  dsimp [contrast, threshold]
  linear_combination -(1 - q) * h0 - q * h1

theorem no_zone_below_threshold {e0 e1 h q : ℝ}
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : h ≤ threshold e0 e1) : 0 ≤ contrast e0 e1 h q := by
  rw [square_decomposition he0 he1]
  exact add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (sub_nonneg.mpr hh))

/-- A negative contrast exists precisely when the curvature exceeds the exact threshold. -/
theorem zone_exists_iff {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1) :
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ contrast e0 e1 h q < 0) ↔ threshold e0 e1 < h := by
  have hs0 : 0 < Real.sqrt e0 := Real.sqrt_pos.mpr he0
  have hs1 : 0 < Real.sqrt e1 := Real.sqrt_pos.mpr he1
  have hs : 0 < Real.sqrt e0 + Real.sqrt e1 := add_pos hs0 hs1
  constructor
  · rintro ⟨q,hq0,hq1,hnegative⟩
    by_contra hh
    have hnonneg := no_zone_below_threshold he0.le he1.le hq0.le hq1.le (le_of_not_gt hh)
    linarith
  · intro hh
    let q : ℝ := Real.sqrt e0 / (Real.sqrt e0 + Real.sqrt e1)
    have hq0 : 0 < q := div_pos hs0 hs
    have hq1 : q < 1 := (div_lt_one hs).mpr (by linarith)
    have hz : (1 - q) * Real.sqrt e0 - q * Real.sqrt e1 = 0 := by
      dsimp [q]
      field_simp
      ring
    refine ⟨q,hq0,hq1,?_⟩
    rw [square_decomposition he0.le he1.le, hz]
    simpa using mul_neg_of_pos_of_neg
      (mul_pos hq0 (sub_pos.mpr hq1)) (sub_neg.mpr hh)

theorem common_inheritance_positive {e0 e1 q : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < contrast e0 e1 0 q := by
  dsimp [contrast]
  have hm0 := mul_nonneg (sub_nonneg.mpr hq1) he0.le
  have hm1 := mul_nonneg hq0 he1.le
  by_cases hq : q = 0
  · simpa [hq] using he0
  · have hprod := mul_pos (lt_of_le_of_ne hq0 (Ne.symm hq)) he1
    nlinarith

theorem correlation_threshold_iff {e0 e1 k alpha : ℝ} (hk : 0 < k) :
    threshold e0 e1 < (1 - alpha) * k ↔ alpha < criticalCorrelation e0 e1 k := by
  have hc : (threshold e0 e1 / k) * k = threshold e0 e1 :=
    div_mul_cancel₀ _ (ne_of_gt hk)
  dsimp [criticalCorrelation]
  constructor <;> intro hh
  · by_contra ha
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt ha) hk.le
    nlinarith
  · have hm := mul_lt_mul_of_pos_right hh hk
    nlinarith

theorem discriminant_positive {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) : 0 < discriminant e0 e1 h := by
  have hs0 := Real.sqrt_pos.mpr he0
  have hs1 := Real.sqrt_pos.mpr he1
  have hsq0 := Real.sq_sqrt he0.le
  have hsq1 := Real.sq_sqrt he1.le
  have hp : 0 < h - (Real.sqrt e0 + Real.sqrt e1) ^ 2 := by
    exact sub_pos.mpr hh
  have hm : 0 < h - (Real.sqrt e0 - Real.sqrt e1) ^ 2 := by
    dsimp [threshold] at hh
    nlinarith [mul_pos hs0 hs1]
  have hid : discriminant e0 e1 h =
      (h - (Real.sqrt e0 + Real.sqrt e1) ^ 2) *
        (h - (Real.sqrt e0 - Real.sqrt e1) ^ 2) := by
    calc
      discriminant e0 e1 h =
          (h - (Real.sqrt e0)^2 - (Real.sqrt e1)^2)^2 -
            4 * (Real.sqrt e0)^2 * (Real.sqrt e1)^2 := by
        rw [hsq0, hsq1]
        rfl
      _ = _ := by ring
  rw [hid]
  exact mul_pos hp hm

theorem root_factorization {e0 e1 h q : ℝ} (hh : h ≠ 0)
    (hd : 0 ≤ discriminant e0 e1 h) :
    contrast e0 e1 h q = h * (q - lowerRoot e0 e1 h) * (q - upperRoot e0 e1 h) := by
  have hs := Real.sq_sqrt hd
  have hden : (4:ℝ) * h ≠ 0 := mul_ne_zero (by norm_num) hh
  calc
    contrast e0 e1 h q =
        ((2 * h * q - (h + e0 - e1))^2 - discriminant e0 e1 h) / (4 * h) := by
      apply (eq_div_iff hden).mpr
      dsimp [contrast, discriminant]
      ring
    _ = ((2 * h * q - (h + e0 - e1))^2 -
        (Real.sqrt (discriminant e0 e1 h))^2) / (4 * h) := by rw [hs]
    _ = _ := by
      dsimp [lowerRoot, upperRoot]
      field_simp [hh]
      ring

theorem roots_inside {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) :
    0 < lowerRoot e0 e1 h ∧ lowerRoot e0 e1 h < upperRoot e0 e1 h ∧
      upperRoot e0 e1 h < 1 := by
  have hs0 := Real.sqrt_pos.mpr he0
  have hs1 := Real.sqrt_pos.mpr he1
  have hsq0 := Real.sq_sqrt he0.le
  have hsq1 := Real.sq_sqrt he1.le
  have hh0 : 0 < h := lt_of_le_of_lt (sq_nonneg _) hh
  have hd := discriminant_positive he0 he1 hh
  have hsd := Real.sqrt_pos.mpr hd
  have hsqd := Real.sq_sqrt hd.le
  have hsum : e0 + e1 < h := by
    dsimp [threshold] at hh
    nlinarith [mul_pos hs0 hs1]
  have hn : 0 < h + e0 - e1 := by linarith
  have hn' : 0 < h - e0 + e1 := by linarith
  have hsdn : Real.sqrt (discriminant e0 e1 h) < h + e0 - e1 := by
    by_contra hnot
    have hle := (sq_le_sq₀ hn.le hsd.le).mpr (le_of_not_gt hnot)
    rw [hsqd] at hle
    dsimp [discriminant] at hle
    nlinarith [mul_pos hh0 he0]
  have hsdn' : Real.sqrt (discriminant e0 e1 h) < h - e0 + e1 := by
    by_contra hnot
    have hle := (sq_le_sq₀ hn'.le hsd.le).mpr (le_of_not_gt hnot)
    rw [hsqd] at hle
    dsimp [discriminant] at hle
    nlinarith [mul_pos hh0 he1]
  dsimp [lowerRoot, upperRoot]
  constructor
  · exact div_pos (sub_pos.mpr hsdn) (by positivity)
  constructor
  · exact (div_lt_div_iff_of_pos_right (show 0 < 2 * h by positivity)).mpr (by linarith)
  · exact (div_lt_one (show 0 < 2 * h by positivity)).mpr (by linarith)

/-- The entire anomaly set is one open interval, with the stated explicit endpoints. -/
theorem full_interval {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) (q : ℝ) :
    contrast e0 e1 h q < 0 ↔ lowerRoot e0 e1 h < q ∧ q < upperRoot e0 e1 h := by
  have hh0 : 0 < h := lt_of_le_of_lt (sq_nonneg _) hh
  have hd := discriminant_positive he0 he1 hh
  obtain ⟨_,hlh,_⟩ := roots_inside he0 he1 hh
  rw [root_factorization (ne_of_gt hh0) hd.le]
  constructor
  · intro hn
    constructor
    · by_contra hq
      have hq' : q ≤ lowerRoot e0 e1 h := le_of_not_gt hq
      have h1 : h * (q - lowerRoot e0 e1 h) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hh0.le (sub_nonpos.mpr hq')
      have h2 : q - upperRoot e0 e1 h ≤ 0 := by linarith
      have hp := mul_nonneg_of_nonpos_of_nonpos h1 h2
      linarith
    · by_contra hq
      have hq' : upperRoot e0 e1 h ≤ q := le_of_not_gt hq
      have h1 : 0 ≤ h * (q - lowerRoot e0 e1 h) := by
        apply mul_nonneg hh0.le
        linarith
      have hp := mul_nonneg h1 (sub_nonneg.mpr hq')
      linarith
  · rintro ⟨hl,hu⟩
    exact mul_neg_of_pos_of_neg (mul_pos hh0 (sub_pos.mpr hl)) (sub_neg.mpr hu)

theorem interval_width {e0 e1 h : ℝ} (hh : h ≠ 0) :
    upperRoot e0 e1 h - lowerRoot e0 e1 h = Real.sqrt (discriminant e0 e1 h) / h := by
  dsimp [upperRoot, lowerRoot]
  field_simp
  ring

/-- Under increasingly strong common routing, the anomaly set can only shrink. -/
theorem correlation_monotone {e0 e1 k q a b : ℝ}
    (hk : 0 ≤ k) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : a ≤ b) :
    contrast e0 e1 ((1 - a) * k) q ≤ contrast e0 e1 ((1 - b) * k) q := by
  have hp := mul_nonneg (sub_nonneg.mpr hab)
    (mul_nonneg hk (mul_nonneg hq0 (sub_nonneg.mpr hq1)))
  dsimp [contrast]
  nlinarith

end LogDetAnomalies
