import CentroidSOCP.Geometry

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

/-- Each product constraint is exactly a Lorentz-cone constraint with entries
affine in the variable candidate length when the datum length is fixed. -/
theorem rotated_cone_iff {a b v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    l2 (fun r : Fin 2 => if r = 0 then 2 * a * b else v - w) ≤ v + w ↔
      (a * b) ^ 2 ≤ v * w := by
  rw [← sq_le_sq₀ (l2_nonneg _) (add_nonneg hv hw), l2_sq]
  simp only [Fin.sum_univ_succ]
  norm_num
  constructor <;> intro h <;> nlinarith

theorem left_time_nonneg (a : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ leftTime a v :=
  div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) hv)

theorem left_time_le_one (a : ℝ) {v : ℝ} (hv : 0 ≤ v) : leftTime a v ≤ 1 := by
  by_cases hd : a ^ 2 + v = 0
  · simp [leftTime, hd]
  have hp : 0 < a ^ 2 + v := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  exact (div_le_one hp).2 (by linarith)

theorem left_time_zero {a v : ℝ} (hv : 0 ≤ v) (ht : leftTime a v = 0) : a = 0 := by
  by_contra ha
  have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hden : 0 < a ^ 2 + v := by linarith
  have hp : 0 < leftTime a v := div_pos hsq hden
  linarith

theorem right_time_bounds {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    0 ≤ rightTime b w ∧ rightTime b w < 1 := by
  have hsq : 0 < b ^ 2 := sq_pos_of_pos hb
  have hden : 0 < b ^ 2 + w := by linarith
  exact ⟨div_nonneg hw hden.le, (div_lt_one hden).2 (by linarith)⟩

/-- The cone constraint schedules incompatible edges without overlap, even
when a candidate edge has length zero. -/
theorem cone_time_order {a b v w : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hcone : (a * b) ^ 2 ≤ v * w) : leftTime a v ≤ rightTime b w := by
  by_cases ha : a = 0
  · simpa [leftTime, ha] using (right_time_bounds hb hw).1
  have hda : 0 < a ^ 2 + v := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) hv
  have hdb : 0 < b ^ 2 + w := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) hw
  unfold leftTime rightTime
  rw [div_le_div_iff₀ hda hdb]
  nlinarith

theorem left_time_energy {a v : ℝ} (hv : 0 ≤ v) :
    a ^ 2 / leftTime a v ≤ a ^ 2 + v := by
  by_cases ha : a = 0
  · simpa [ha, leftTime] using hv
  have hsq : a ^ 2 ≠ 0 := pow_ne_zero _ ha
  have hden : a ^ 2 + v ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) hv)
  apply le_of_eq
  unfold leftTime
  field_simp [hsq, hden]
  <;> ring

theorem right_time_energy {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    b ^ 2 / (1 - rightTime b w) = b ^ 2 + w := by
  have hsq : b ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hb)
  have hden : b ^ 2 + w ≠ 0 := ne_of_gt
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) hw)
  have hd : 1 - rightTime b w = b ^ 2 / (b ^ 2 + w) := by
    unfold rightTime
    field_simp [hden]
    <;> ring
  rw [hd]
  field_simp [hsq, hden]
  <;> ring

theorem retire_nonneg {a τ t : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    0 ≤ retire a τ t := mul_nonneg ha (div_nonneg (le_max_right _ _) hτ)

theorem appear_nonneg {b σ t : ℝ} (hb : 0 ≤ b) (hσ : σ < 1) :
    0 ≤ appear b σ t := mul_nonneg hb (div_nonneg (le_max_right _ _) (by linarith))

theorem retire_of_le {a τ t : ℝ} (h : τ ≤ t) : retire a τ t = 0 := by
  simp [retire, max_eq_right (sub_nonpos.mpr h)]

theorem appear_of_le {b σ t : ℝ} (h : t ≤ σ) : appear b σ t = 0 := by
  simp [appear, max_eq_right (sub_nonpos.mpr h)]

theorem retire_endpoints {a τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hz : τ = 0 → a = 0) : retire a τ 0 = a ∧ retire a τ 1 = 0 := by
  constructor
  · by_cases h : τ = 0
    · simp [h, hz h, retire]
    · simp [retire, max_eq_left hτ, h]
  · exact retire_of_le hτ1

theorem appear_endpoints {b σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ < 1) :
    appear b σ 0 = 0 ∧ appear b σ 1 = b := by
  constructor
  · exact appear_of_le hσ
  · have hp : 0 < 1 - σ := sub_pos.mpr hσ1
    simp [appear, max_eq_left hp.le, ne_of_gt hp]

/-- Coordinate energy on one grid interval is a telescoping potential. -/
theorem retire_step {a τ s t : ℝ} (hst : s < t) (hcut : t ≤ τ ∨ τ ≤ s) :
    (retire a τ s - retire a τ t) ^ 2 / (t - s) =
      (a / τ) * (retire a τ s - retire a τ t) := by
  by_cases hτ : τ = 0
  · simp [retire, hτ]
  rcases hcut with ht | hs
  · have hs : s ≤ τ := hst.le.trans ht
    simp only [retire, max_eq_left (sub_nonneg.mpr hs), max_eq_left (sub_nonneg.mpr ht)]
    field_simp [hτ, ne_of_gt (sub_pos.mpr hst)]
    <;> ring
  · rw [retire_of_le hs, retire_of_le (hs.trans hst.le)]
    simp

theorem appear_step {b σ s t : ℝ} (hst : s < t) (hcut : t ≤ σ ∨ σ ≤ s) :
    (appear b σ s - appear b σ t) ^ 2 / (t - s) =
      (b / (1 - σ)) * (appear b σ t - appear b σ s) := by
  by_cases hσ : 1 - σ = 0
  · simp [appear, hσ]
  rcases hcut with ht | hs
  · rw [appear_of_le (hst.le.trans ht), appear_of_le ht]
    simp
  · have ht : σ ≤ t := hs.trans hst.le
    simp only [appear, max_eq_left (sub_nonneg.mpr hs), max_eq_left (sub_nonneg.mpr ht)]
    field_simp [hσ, ne_of_gt (sub_pos.mpr hst)]
    <;> ring

theorem common_step {c d s t : ℝ} (hst : s < t) :
    (((1 - s) * c + s * d) - ((1 - t) * c + t * d)) ^ 2 / (t - s) =
      (d - c) * (((1 - t) * c + t * d) - ((1 - s) * c + s * d)) := by
  field_simp [ne_of_gt (sub_pos.mpr hst)]
  <;> ring

end CentroidSOCP
