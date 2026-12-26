module

public import HybridConsistency.Channel

@[expose] public section
namespace HybridConsistency

lemma pendant_tail_bounds (f t : ℝ) : 0 ≤ pendantTail f t ∧ pendantTail f t < 1 := by
  have hm : 0 ≤ max (t - f) 0 := le_max_right _ _
  have he : Real.exp (-2 * max (t - f) 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-2 * max (t - f) 0)
  unfold pendantTail
  constructor <;> linarith

theorem conditional_contrast_bounds (f t : ℝ) (hf : 0 < f) :
    0 < conditionalContrast f t ∧ conditionalContrast f t ≤ 1 ∧
      f / (f + 3 / 2) ≤ conditionalContrast f t := by
  obtain ⟨h0, h1⟩ := pendant_tail_bounds f t
  have hd : 0 < f + (3 / 2) * pendantTail f t := by nlinarith
  have hd' : 0 < f + 3 / 2 := by linarith
  unfold conditionalContrast
  refine ⟨div_pos hf hd, ?_, ?_⟩
  · apply (div_le_iff₀ hd).mpr
    nlinarith
  · apply (div_le_div_iff₀ hd' hd).mpr
    exact mul_le_mul_of_nonneg_left (by nlinarith :
      f + (3 / 2) * pendantTail f t ≤ f + 3 / 2) hf.le

theorem conditional_contrast_antitone (f : ℝ) (hf : 0 < f) :
    Antitone (conditionalContrast f) := by
  intro s t hst
  have hm : max (s - f) 0 ≤ max (t - f) 0 :=
    max_le_max (by linarith) le_rfl
  have he : Real.exp (-2 * max (t - f) 0) ≤
      Real.exp (-2 * max (s - f) 0) := Real.exp_le_exp.mpr (by linarith)
  have ht : pendantTail f s ≤ pendantTail f t := by unfold pendantTail; linarith
  have hs0 := (pendant_tail_bounds f s).1
  have ht0 := (pendant_tail_bounds f t).1
  have hds : 0 < f + (3 / 2) * pendantTail f s := by nlinarith
  have hdt : 0 < f + (3 / 2) * pendantTail f t := by nlinarith
  unfold conditionalContrast
  apply (div_le_div_iff₀ hdt hds).mpr
  exact mul_le_mul_of_nonneg_left (by nlinarith :
    f + (3 / 2) * pendantTail f s ≤ f + (3 / 2) * pendantTail f t) hf.le

theorem short_length_contrast (f t : ℝ) (hf : 0 < f) (ht : t ≤ f) :
    conditionalContrast f t = 1 := by
  have hm : max (t - f) 0 = 0 := max_eq_right (sub_nonpos.mpr ht)
  simp [conditionalContrast, pendantTail, hm, ne_of_gt hf]

theorem density_positive (f t : ℝ) (hf : 0 < f) (ht : 0 < t) :
    0 < densitySignal f t ∧ 0 ≤ densityDiscordant f t ∧ 0 < densityTotal f t := by
  have hc : 0 < densitySignal f t :=
    mul_pos (Real.exp_pos _) (lt_min ht hf)
  have hb : 0 ≤ densityDiscordant f t := by
    unfold densityDiscordant
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pendant_tail_bounds f t).1)
      (by norm_num)
  refine ⟨hc, hb, ?_⟩
  unfold densityTotal
  linarith

/-- Pointwise normalization of the literal three topology densities. -/
theorem density_normalization (f t : ℝ) (hf : 0 < f) :
    densityMasses f t = fun i => densityTotal f t * mscMasses (conditionalContrast f t) i := by
  have hd : 0 < f + (3 / 2) * pendantTail f t := by
    have h := (pendant_tail_bounds f t).1
    nlinarith
  have hid : densityTotal f t * conditionalContrast f t = densitySignal f t := by
    by_cases ht : t ≤ f
    · have hm : max (t - f) 0 = 0 := max_eq_right (sub_nonpos.mpr ht)
      rw [short_length_contrast f t hf ht]
      simp [densityTotal, densityDiscordant, pendantTail, hm]
    · have hft : f ≤ t := le_of_not_ge ht
      unfold densityTotal densitySignal densityDiscordant conditionalContrast
      rw [min_eq_right hft]
      let d := f + (3 / 2) * pendantTail f t
      have hfactor : Real.exp (-t) * f + 3 * (Real.exp (-t) * pendantTail f t / 2) =
          Real.exp (-t) * d := by dsimp [d]; ring
      rw [hfactor]
      change (Real.exp (-t) * d) * (f / d) = Real.exp (-t) * f
      calc
        _ = (Real.exp (-t) * f) * (d / d) := by ring
        _ = _ := by rw [div_self (ne_of_gt hd), mul_one]
  funext i
  fin_cases i <;> simp [densityMasses, mscMasses] <;>
    unfold densityTotal at hid ⊢ <;> nlinarith [hid]

theorem density_calibrated_gap (f t a : ℝ) (p : Fin 3 → ℝ) (hf : 0 < f) :
    (calibratedScore (densityMasses f t) a p 0 - calibratedScore (densityMasses f t) a p 1 =
      densityTotal f t * channelGap a (p 0) (p 1) (conditionalContrast f t)) ∧
    (calibratedScore (densityMasses f t) a p 0 - calibratedScore (densityMasses f t) a p 2 =
      densityTotal f t * channelGap a (p 0) (p 2) (conditionalContrast f t)) := by
  rw [density_normalization f t hf]
  constructor
  · rw [score_scaling, score_scaling, ← mul_sub, (calibrated_gap_formula a _ p).1]
  · rw [score_scaling, score_scaling, ← mul_sub, (calibrated_gap_formula a _ p).2]

end HybridConsistency
