import SupertreeRate.Defs

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace SupertreeRate

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem positive_cap_geometry (u y : E) (a t : ℝ)
    (hu : ‖u‖ = 1) (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a)
    (hy : ‖y - (4 * a) • u‖ ≤ a) :
    ‖y‖ ≤ 5 * a ∧ ‖y - t • u‖ ≤ 6 * a ∧
      t / 3 ≤ ‖y‖ - ‖y - t • u‖ := by
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hi := (abs_real_inner_le_norm (y - (4 * a) • u) u).trans
    (by simpa [hu] using hy)
  have hyi : 3 * a ≤ ⟪y, u⟫_ℝ := by
    have := (abs_le.mp hi).1
    simp only [inner_sub_left, real_inner_smul_left, huu, mul_one] at this
    linarith
  have hn4 : ‖(4 * a) • u‖ = 4 * a := by
    simp [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 * a)]
  have hnt : ‖t • u‖ = t := by
    simp [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg ht]
  have hny : ‖y‖ ≤ 5 * a := by
    have h := norm_add_le (y - (4 * a) • u) ((4 * a) • u)
    rw [sub_add_cancel, hn4] at h
    linarith
  have hnsub : ‖y - t • u‖ ≤ 6 * a := by
    have h := norm_sub_le y (t • u)
    rw [hnt] at h
    linarith
  refine ⟨hny, hnsub, ?_⟩
  by_cases ht0 : t = 0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hs := norm_sub_sq_real y (t • u)
  rw [real_inner_smul_right, hnt] at hs
  have hit := mul_le_mul_of_nonneg_left hyi (show 0 ≤ 2 * t by positivity)
  have ht2 := mul_le_mul_of_nonneg_right hta ht
  have hsquare : 5 * a * t ≤ ‖y‖ ^ 2 - ‖y - t • u‖ ^ 2 := by
    nlinarith
  have hsum : ‖y‖ + ‖y - t • u‖ ≤ 11 * a := by linarith
  by_contra h
  have hd : ‖y‖ - ‖y - t • u‖ < t / 3 := lt_of_not_ge h
  have h1 := mul_nonneg (sub_nonneg.mpr hd.le)
    (add_nonneg (norm_nonneg y) (norm_nonneg (y - t • u)))
  have h2 := mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ t / 3 by positivity)
  nlinarith [mul_pos ha htp]

theorem negative_cap_geometry (u y : E) (a t : ℝ)
    (hu : ‖u‖ = 1) (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a)
    (hy : ‖y - (-4 * a) • u‖ ≤ a) :
    ‖y‖ ≤ 5 * a ∧ ‖y - t • u‖ ≤ 6 * a ∧
      t / 3 ≤ ‖y - t • u‖ - ‖y‖ := by
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hi := (abs_real_inner_le_norm (y - (-4 * a) • u) u).trans
    (by simpa [hu] using hy)
  have hyi : ⟪y, u⟫_ℝ ≤ -3 * a := by
    have := (abs_le.mp hi).2
    simp only [inner_sub_left, real_inner_smul_left, huu, mul_one] at this
    linarith
  have hn4 : ‖(-4 * a) • u‖ = 4 * a := by
    simp [norm_smul, hu, Real.norm_eq_abs, abs_of_nonpos (by linarith : -4 * a ≤ 0)]
  have hnt : ‖t • u‖ = t := by
    simp [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg ht]
  have hny : ‖y‖ ≤ 5 * a := by
    have h := norm_add_le (y - (-4 * a) • u) ((-4 * a) • u)
    rw [sub_add_cancel, hn4] at h
    linarith
  have hnsub : ‖y - t • u‖ ≤ 6 * a := by
    have h := norm_sub_le y (t • u)
    rw [hnt] at h
    linarith
  refine ⟨hny, hnsub, ?_⟩
  by_cases ht0 : t = 0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hs := norm_sub_sq_real y (t • u)
  rw [real_inner_smul_right, hnt] at hs
  have hit := mul_le_mul_of_nonneg_left hyi (show 0 ≤ 2 * t by positivity)
  have hsquare : 6 * a * t ≤ ‖y - t • u‖ ^ 2 - ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg t]
  have hsum : ‖y‖ + ‖y - t • u‖ ≤ 11 * a := by linarith
  by_contra h
  have hd : ‖y - t • u‖ - ‖y‖ < t / 3 := lt_of_not_ge h
  have h1 := mul_nonneg (sub_nonneg.mpr hd.le)
    (add_nonneg (norm_nonneg y) (norm_nonneg (y - t • u)))
  have h2 := mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ t / 3 by positivity)
  nlinarith [mul_pos ha htp]

end InnerProduct

theorem cap_volume {d : ℕ} (a : ℝ) (u : Chart d) :
    (volume : Measure (Chart d)).real (positiveCap a u) = capVolume d a ∧
    (volume : Measure (Chart d)).real (negativeCap a u) = capVolume d a := by
  constructor
  · exact addHaar_real_closedBall_center volume ((4 * a) • u) a
  · exact addHaar_real_closedBall_center volume ((-4 * a) • u) a

theorem cap_volume_pos (d : ℕ) (a : ℝ) (ha : 0 < a) :
    0 < capVolume d a := by
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Chart d) ha).ne'
    measure_closedBall_lt_top.ne

theorem positive_cap_subset_patch {d : ℕ} (a : ℝ) (u : Chart d)
    (ha : 0 < a) (hu : ‖u‖ = 1) : positiveCap a u ⊆ patch a := by
  intro y hy
  have hgeom := positive_cap_geometry u y a 0 hu ha (by norm_num) ha.le
    (by simpa [positiveCap, Metric.mem_closedBall, dist_eq_norm] using hy)
  change dist y 0 ≤ 6 * a
  rw [dist_zero_right]
  linarith [hgeom.1]

theorem negative_cap_subset_patch {d : ℕ} (a : ℝ) (u : Chart d)
    (ha : 0 < a) (hu : ‖u‖ = 1) : negativeCap a u ⊆ patch a := by
  intro y hy
  have hgeom := negative_cap_geometry u y a 0 hu ha (by norm_num) ha.le
    (by simpa [negativeCap, Metric.mem_closedBall, dist_eq_norm] using hy)
  change dist y 0 ≤ 6 * a
  rw [dist_zero_right]
  linarith [hgeom.1]

theorem cap_log_separation {d : ℕ} (a t beta b : ℝ) (u : Chart d)
    (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a) (hbeta : 0 ≤ beta) (hu : ‖u‖ = 1) :
    (∀ y ∈ positiveCap a u,
      beta * t / 3 ≤ logRatio b beta ‖y‖ ‖y - t • u‖) ∨
    (∀ y ∈ negativeCap a u,
      logRatio b beta ‖y‖ ‖y - t • u‖ ≤ -(beta * t / 3)) := by
  by_cases hb : 0 ≤ b
  · left
    intro y hy
    have hg := (positive_cap_geometry u y a t hu ha ht hta
      (by simpa [positiveCap, Metric.mem_closedBall, dist_eq_norm] using hy)).2.2
    have := mul_le_mul_of_nonneg_left hg hbeta
    dsimp [logRatio]
    nlinarith
  · right
    intro y hy
    have hg := (negative_cap_geometry u y a t hu ha ht hta
      (by simpa [negativeCap, Metric.mem_closedBall, dist_eq_norm] using hy)).2.2
    have := mul_le_mul_of_nonneg_left hg hbeta
    dsimp [logRatio]
    linarith

end SupertreeRate
