import CriticalHeight.Defs

noncomputable section

namespace CriticalHeight

def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clip_error (x t ε : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hε : 0 ≤ ε) (h : |x - t| ≤ ε) : |clipUnit x - t| ≤ ε := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  apply abs_le.mpr
  constructor
  · have h1 : t - ε ≤ (1 : ℝ) := by linarith
    have h2 : t - ε ≤ max 0 x := (by linarith : t - ε ≤ x).trans (le_max_right 0 x)
    have h3 : t - ε ≤ clipUnit x := le_min h1 h2
    linarith
  · have h1 : max 0 x ≤ t + ε := max_le (by linarith) (by linarith)
    have h2 : clipUnit x ≤ t + ε := (min_le_right 1 (max 0 x)).trans h1
    linarith

theorem absolute_to_relative (x y A r : ℝ) (hA : 0 < A)
    (hr0 : 0 < r) (hr1 : r < 1)
    (herr : |x - y| ≤ A * (1 - r) / 2) (hmax : A < max x y) :
    0 < x ∧ 0 < y ∧ r * x < y ∧ r * y < x := by
  rcases abs_le.mp herr with ⟨hlo, hhi⟩
  rcases le_total x y with hxy | hyx
  · have hyA : A < y := by simpa [max_eq_right hxy] using hmax
    have hy0 : 0 < y := hA.trans hyA
    have hp := mul_lt_mul_of_pos_right hyA (sub_pos.mpr hr1)
    have ha := mul_pos hA (sub_pos.mpr hr1)
    have hry : r * y < x := by nlinarith
    have hx0 : 0 < x := (mul_pos hr0 hy0).trans hry
    have hrx : r * x < x := by nlinarith [mul_pos (sub_pos.mpr hr1) hx0]
    exact ⟨hx0, hy0, hrx.trans_le hxy, hry⟩
  · have hxA : A < x := by simpa [max_eq_left hyx] using hmax
    have hx0 : 0 < x := hA.trans hxA
    have hp := mul_lt_mul_of_pos_right hxA (sub_pos.mpr hr1)
    have ha := mul_pos hA (sub_pos.mpr hr1)
    have hrx : r * x < y := by nlinarith
    have hy0 : 0 < y := (mul_pos hr0 hx0).trans hrx
    have hry : r * y < y := by nlinarith [mul_pos (sub_pos.mpr hr1) hy0]
    exact ⟨hx0, hy0, hrx, hry.trans_le hyx⟩

theorem log_distance_distortion (d y M τ : ℝ) (hτ : 0 < τ)
    (herr : |Real.exp (-d) - y| ≤
      Real.exp (-(M + τ)) * (1 - Real.exp (-τ)) / 2)
    (hshort : d < M + τ ∨ (0 < y ∧ -Real.log y < M + τ)) :
    0 < y ∧ |-Real.log y - d| < τ := by
  have hr0 := Real.exp_pos (-τ)
  have hr1 : Real.exp (-τ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hmax : Real.exp (-(M + τ)) < max (Real.exp (-d)) y := by
    rcases hshort with hd | ⟨hy, hdy⟩
    · have hx : Real.exp (-(M + τ)) < Real.exp (-d) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact hx.trans_le (le_max_left _ _)
    · have hx : Real.exp (-(M + τ)) < y := by
        have he := Real.exp_lt_exp.mpr (by linarith : -(M + τ) < Real.log y)
        simpa [Real.exp_log hy] using he
      exact hx.trans_le (le_max_right _ _)
  obtain ⟨hx0, hy0, hxy, hyx⟩ := absolute_to_relative
    (Real.exp (-d)) y (Real.exp (-(M + τ))) (Real.exp (-τ))
    (Real.exp_pos _) hr0 hr1 herr hmax
  have hl1 := Real.log_lt_log (mul_pos hr0 hx0) hxy
  have hl2 := Real.log_lt_log (mul_pos hr0 hy0) hyx
  rw [Real.log_mul (ne_of_gt hr0) (ne_of_gt hx0), Real.log_exp, Real.log_exp] at hl1
  rw [Real.log_mul (ne_of_gt hr0) (ne_of_gt hy0), Real.log_exp, Real.log_exp] at hl2
  refine ⟨hy0, abs_lt.mpr ?_⟩
  constructor <;> linarith

end CriticalHeight
