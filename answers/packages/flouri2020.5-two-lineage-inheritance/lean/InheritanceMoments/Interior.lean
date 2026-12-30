module

public import InheritanceMoments.ExtendedDefs
public import InheritanceMoments.Compression

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace InheritanceMoments

/-- Strictly interior moments allow both evaluator calls at nondegenerate networks. -/
theorem interior_bounds {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : m ^ 2 < s) (hs : s < m) :
    0 < interiorLower m s ∧ interiorLower m s < m ∧
    m < interiorUpper m s ∧ interiorUpper m s < 1 ∧
    0 < interiorWeight m s ∧ interiorWeight m s < 1 := by
  have hd : 0 < 2 * (1 - m) := mul_pos (by norm_num) (sub_pos.mpr hm1)
  have hl0 : 0 < interiorLower m s := div_pos (sub_pos.mpr hs) hd
  have hlm : interiorLower m s < m := by
    apply (div_lt_iff₀ hd).mpr
    calc
      m - s < m - m ^ 2 := sub_lt_sub_left hv m
      _ < m * (2 * (1 - m)) := by nlinarith only [mul_pos hm0 (sub_pos.mpr hm1)]
  have hδ : 0 < m - interiorLower m s := sub_pos.mpr hlm
  have hlu : m < interiorUpper m s := by
    exact lt_add_of_pos_right m (div_pos (sub_pos.mpr hv) hδ)
  have hlrel : interiorLower m s * (2 * (1 - m)) = m - s := by
    exact div_mul_cancel₀ _ hd.ne'
  have hu1 : interiorUpper m s < 1 := by
    have hr : (s - m ^ 2) / (m - interiorLower m s) < 1 - m := by
      apply (div_lt_iff₀ hδ).mpr
      nlinarith [hlrel]
    unfold interiorUpper
    linarith
  have hden : 0 < interiorUpper m s - interiorLower m s :=
    sub_pos.mpr (lt_trans hlm hlu)
  refine ⟨hl0, hlm, hlu, hu1, div_pos hδ hden, ?_⟩
  exact (div_lt_one hden).mpr (sub_lt_sub_right hlu _)

theorem interior_moments {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : m ^ 2 < s) (hs : s < m) :
    interiorWeight m s * interiorUpper m s +
      (1 - interiorWeight m s) * interiorLower m s = m ∧
    interiorWeight m s * interiorUpper m s ^ 2 +
      (1 - interiorWeight m s) * interiorLower m s ^ 2 = s := by
  obtain ⟨hl0, hlm, hlu, hu1, hw0, hw1⟩ := interior_bounds hm0 hm1 hv hs
  have hden : interiorUpper m s - interiorLower m s ≠ 0 :=
    (sub_pos.mpr (lt_trans hlm hlu)).ne'
  have hδ : m - interiorLower m s ≠ 0 := (sub_pos.mpr hlm).ne'
  have hroot : (interiorUpper m s - m) * (m - interiorLower m s) = s - m ^ 2 := by
    simp only [interiorUpper, add_sub_cancel_left]
    exact div_mul_cancel₀ _ hδ
  constructor
  · unfold interiorWeight
    field_simp [hden]
    ring
  · have he : interiorWeight m s * interiorUpper m s ^ 2 +
        (1 - interiorWeight m s) * interiorLower m s ^ 2 =
        m * (interiorUpper m s + interiorLower m s) -
          interiorUpper m s * interiorLower m s := by
      unfold interiorWeight
      field_simp [hden]
      ring
    rw [he]
    nlinarith [hroot]

theorem twoNode_moment (x y w : unitInterval) (k : ℕ) :
    moment (twoNodeLaw x y w) k =
      (w : ℝ) * (y : ℝ) ^ k + (1 - (w : ℝ)) * (x : ℝ) ^ k := by
  simp [moment, twoNodeLaw, integral_bernoulliMeasure, smul_eq_mul]

/-- The constructive rule uses two strictly interior fixed-inheritance calls. -/
theorem interior_two_call_reduction (μ : Law)
    (hm0 : 0 < moment μ 1) (hm1 : moment μ 1 < 1)
    (hv : moment μ 1 ^ 2 < moment μ 2) (hs : moment μ 2 < moment μ 1) :
    ∃ x y w : unitInterval,
      (0 < (x : ℝ) ∧ (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < 1 ∧
       0 < (w : ℝ) ∧ (w : ℝ) < 1) ∧
      SameMoments μ (twoNodeLaw x y w) 2 ∧
      ∀ c K, pulseAverage μ c K =
        (1 - (w : ℝ)) * pulseLikelihood c K x + (w : ℝ) * pulseLikelihood c K y := by
  obtain ⟨hl0, hlm, hlu, hu1, hw0, hw1⟩ := interior_bounds hm0 hm1 hv hs
  obtain ⟨hmean, hsecond⟩ := interior_moments hm0 hm1 hv hs
  let x : unitInterval := ⟨interiorLower (moment μ 1) (moment μ 2),
    hl0.le, (lt_trans hlm hm1).le⟩
  let y : unitInterval := ⟨interiorUpper (moment μ 1) (moment μ 2),
    (lt_trans hm0 hlu).le, hu1.le⟩
  let w : unitInterval := ⟨interiorWeight (moment μ 1) (moment μ 2), hw0.le, hw1.le⟩
  have hsame : SameMoments μ (twoNodeLaw x y w) 2 := by
    intro k hk
    have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases he with rfl | rfl | rfl
    · simp
    · simpa [twoNode_moment, x, y, w] using hmean.symm
    · simpa [twoNode_moment, x, y, w] using hsecond.symm
  refine ⟨x, y, w, ⟨hl0, lt_trans hlm hlu, hu1, hw0, hw1⟩, hsame, ?_⟩
  intro c K
  calc
    pulseAverage μ c K = pulseAverage (twoNodeLaw x y w) c K :=
      pulseAverage_eq_of_moments (hsame 1 (by omega)) (hsame 2 (by omega)) c K
    _ = _ := by
      simp [pulseAverage, twoNodeLaw, integral_bernoulliMeasure, smul_eq_mul]
      ring

end InheritanceMoments
