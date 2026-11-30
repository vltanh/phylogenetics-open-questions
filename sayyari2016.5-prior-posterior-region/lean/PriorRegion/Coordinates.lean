import PriorRegion.Unbounded

noncomputable section
open Set MeasureTheory
namespace PriorRegion

theorem oddsCoordinate_ge_one {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 ≤ oddsCoordinate b t := by
  apply Real.one_le_rpow
  · have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
    linarith
  · exact hb

theorem oddsCoordinate_gt_one {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    1 < oddsCoordinate b t := by
  apply Real.one_lt_rpow
  · have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    linarith
  · exact hb

theorem branchCoordinate_nonneg {b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z) :
    0 ≤ branchCoordinate b z := by
  apply Real.log_nonneg
  have hr : 1 ≤ z ^ (1 / b) := Real.one_le_rpow hz (by positivity)
  linarith

theorem branchCoordinate_pos {b z : ℝ} (hb : 0 < b) (hz : 1 < z) :
    0 < branchCoordinate b z := by
  apply Real.log_pos
  have hr : 1 < z ^ (1 / b) := Real.one_lt_rpow hz (by positivity)
  linarith

theorem branchCoordinate_inverse {b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z) :
    oddsCoordinate b (branchCoordinate b z) = z := by
  have hr : 1 ≤ z ^ (1 / b) := Real.one_le_rpow hz (by positivity)
  have hp : 0 < (z ^ (1 / b) + 2) / 3 := by linarith
  dsimp [oddsCoordinate, branchCoordinate]
  rw [Real.exp_log hp]
  have he : 3 * ((z ^ (1 / b) + 2) / 3) - 2 = z ^ (1 / b) := by ring
  rw [he, ← Real.rpow_mul (by linarith : 0 ≤ z)]
  have hexp : (1 / b) * b = 1 := by field_simp [hb.ne']
  rw [hexp, Real.rpow_one]

theorem branchCoordinate_interval {b T₀ T₁ z : ℝ} (hb : 0 < b)
    (hT₀ : 0 ≤ T₀) (hT : T₀ ≤ T₁)
    (hz : z ∈ Icc (oddsCoordinate b T₀) (oddsCoordinate b T₁)) :
    branchCoordinate b z ∈ Icc T₀ T₁ := by
  have hz1 : 1 ≤ z := (oddsCoordinate_ge_one hb.le hT₀).trans hz.1
  have hrz : 1 ≤ z ^ (1 / b) := Real.one_le_rpow hz1 (by positivity)
  have hp : 0 < (z ^ (1 / b) + 2) / 3 := by linarith
  have hbase₀ : 0 ≤ 3 * Real.exp T₀ - 2 := by
    have := Real.one_le_exp_iff.mpr hT₀
    linarith
  have hbase₁ : 0 ≤ 3 * Real.exp T₁ - 2 := by
    have := Real.one_le_exp_iff.mpr (hT₀.trans hT)
    linarith
  have hexp : b * (1 / b) = 1 := by field_simp [hb.ne']
  have hlow := Real.rpow_le_rpow (Real.rpow_nonneg hbase₀ b) hz.1 (by positivity : 0 ≤ 1 / b)
  have hupp := Real.rpow_le_rpow (by linarith : 0 ≤ z) hz.2 (by positivity : 0 ≤ 1 / b)
  dsimp [oddsCoordinate] at hlow hupp
  rw [← Real.rpow_mul hbase₀, hexp, Real.rpow_one] at hlow
  rw [← Real.rpow_mul hbase₁, hexp, Real.rpow_one] at hupp
  constructor
  · apply Real.exp_le_exp.mp
    rw [branchCoordinate, Real.exp_log hp]
    nlinarith
  · apply Real.exp_le_exp.mp
    rw [branchCoordinate, Real.exp_log hp]
    nlinarith

/-- Strict positivity of the transformed branch is preserved on taking expectations. -/
theorem strict_mean_gt_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} (hz : Integrable z μ)
    (hs : ∀ᵐ ω ∂μ, 1 < z ω) : 1 < ∫ ω, z ω ∂μ := by
  have hle : 1 ≤ ∫ ω, z ω ∂μ := by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) hz (hs.mono fun _ h => h.le)
  have hne : (∫ ω, z ω ∂μ) ≠ 1 := by
    intro he
    have hae : (fun _ : Ω => (1 : ℝ)) =ᵐ[μ] z :=
      (integral_eq_iff_of_ae_le (integrable_const _) hz (hs.mono fun _ h => h.le)).1
        (by simp [he])
    obtain ⟨ω, hω, hstrict⟩ := (hae.and hs).exists
    exact (ne_of_lt hstrict) hω
  exact lt_of_le_of_ne hle (Ne.symm hne)

theorem positive_integral_region {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hz : Integrable z μ) (hp : Integrable (fun ω => (z ω) ^ α) μ)
    (hs : ∀ᵐ ω ∂μ, 1 < z ω) :
    1 < (∫ ω, z ω ∂μ) ∧ (∫ ω, z ω ∂μ) ^ α ≤ (∫ ω, (z ω) ^ α ∂μ) := by
  have hx := strict_mean_gt_one μ hz hs
  rcases unbounded_integral_region μ hα hz hp (hs.mono fun _ h => h.le) with h | h
  · exact False.elim ((ne_of_gt hx) h.1)
  · exact h

theorem positive_tied_top_attainment {b x : ℝ} (hb : 0 < b) (hx : 1 < x) :
    ∃ t, 0 < t ∧
      posterior (oddsCoordinate b t) (oddsCoordinate b t) = posterior x x := by
  exact ⟨branchCoordinate b x, branchCoordinate_pos hb hx,
    by rw [branchCoordinate_inverse hb hx.le]⟩

theorem positive_tied_bottom_attainment {a y : ℝ} (ha : 0 < a) (hy : 1 < y) :
    ∃ t, 0 < t ∧ posterior 1 (oddsCoordinate a t) = posterior 1 y := by
  exact ⟨branchCoordinate a y, branchCoordinate_pos ha hy,
    by rw [branchCoordinate_inverse ha hy.le]⟩

theorem posterior_injective {x y x' y' : ℝ}
    (hD : 1 + x + y ≠ 0) (hD' : 1 + x' + y' ≠ 0)
    (h : posterior x y = posterior x' y') : x = x' ∧ y = y' := by
  have hx := congrArg (fun P : Fin 3 → ℝ => P 1 / P 2) h
  have hy := congrArg (fun P : Fin 3 → ℝ => P 0 / P 2) h
  rw [(posterior_odds hD).1, (posterior_odds hD').1] at hx
  rw [(posterior_odds hD).2, (posterior_odds hD').2] at hy
  exact ⟨hx, hy⟩

/-- A point prior can realize a vector exactly when its odds lie on the power curve. -/
theorem point_prior_iff {α x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    (∃ z, 1 ≤ z ∧ posterior x y = posterior z (z ^ α)) ↔ y = x ^ α := by
  constructor
  · rintro ⟨z, hz, hp⟩
    have hD : 1 + x + y ≠ 0 := ne_of_gt (by linarith : 0 < 1 + x + y)
    have hp0 : 0 ≤ z ^ α := Real.rpow_nonneg (by linarith) _
    have hD' : 1 + z + z ^ α ≠ 0 := ne_of_gt (by linarith : 0 < 1 + z + z ^ α)
    rcases posterior_injective hD hD' hp with ⟨h₁, h₂⟩
    simpa [h₁] using h₂
  · intro he
    exact ⟨x, hx, by rw [he]⟩

end PriorRegion
