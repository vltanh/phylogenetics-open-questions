module
public import Mathlib
public noncomputable section

open MeasureTheory Set

namespace EndpointTesting

def endpointKernel (gap x : ℝ) : ℝ :=
  ((Real.sqrt (x + gap) + Real.sqrt x) ^ 2)⁻¹

private theorem kernelIntegrable (gap a b : ℝ) (hg : 0 < gap) (ha : 0 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (endpointKernel gap) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  have hc : Continuous fun x : ℝ => Real.sqrt (x + gap) + Real.sqrt x :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).add Real.continuous_sqrt
  apply (hc.pow 2).continuousOn.inv₀
  intro x hx
  have hxa : 0 ≤ x := ha.trans hx.1
  have h : 0 < Real.sqrt (x + gap) := Real.sqrt_pos.2 (by linarith)
  exact pow_ne_zero _ (add_pos_of_pos_of_nonneg h (Real.sqrt_nonneg x)).ne'

private theorem inverseIntegrable (gap a b : ℝ) (ha : 0 < a + gap) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => (x + gap)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply (continuous_id.add continuous_const).continuousOn.inv₀
  intro x hx
  exact (show 0 < x + gap by linarith [hx.1]).ne'

private theorem kernelBounds {gap x : ℝ} (hg : 0 < gap) (hx : 0 < x) :
    (1 / 4 : ℝ) * (x + gap)⁻¹ ≤ endpointKernel gap x ∧
      endpointKernel gap x ≤ (1 / 4 : ℝ) * x⁻¹ := by
  have hxp : 0 ≤ x + gap := by linarith
  have h1 := Real.sqrt_nonneg (x + gap)
  have h2 := Real.sqrt_nonneg x
  have h3 : Real.sqrt x ≤ Real.sqrt (x + gap) := Real.sqrt_le_sqrt (by linarith)
  have hlo : 4*x ≤ (Real.sqrt (x + gap) + Real.sqrt x)^2 := by
    calc
      4*x = (2 * Real.sqrt x)^2 := by nlinarith [Real.sq_sqrt hx.le]
      _ ≤ _ := by gcongr; linarith
  have hhi : (Real.sqrt (x + gap) + Real.sqrt x)^2 ≤ 4*(x + gap) := by
    calc
      _ ≤ (2 * Real.sqrt (x + gap))^2 := by gcongr; linarith
      _ = _ := by nlinarith [Real.sq_sqrt hxp]
  have hden : 0 < (Real.sqrt (x + gap) + Real.sqrt x)^2 := by
    exact (show 0 < 4*x by positivity).trans_le hlo
  unfold endpointKernel
  constructor
  · have bound := (inv_le_inv₀ (show 0 < 4 * (x + gap) by positivity) hden).2 hhi
    simpa [one_div, mul_comm] using bound
  · have bound := (inv_le_inv₀ hden (show 0 < 4*x by positivity)).2 hlo
    simpa [one_div, mul_comm] using bound

private theorem kernelSmall {gap x : ℝ} (hg : 0 < gap) (hx : 0 ≤ x) :
    0 ≤ endpointKernel gap x ∧ endpointKernel gap x ≤ gap⁻¹ := by
  have hxp : 0 ≤ x + gap := by linarith
  have h0 := Real.sqrt_nonneg x
  have h1 := Real.sqrt_nonneg (x + gap)
  have h : gap ≤ (Real.sqrt (x + gap) + Real.sqrt x)^2 := by
    calc
      gap ≤ x + gap := by linarith
      _ = (Real.sqrt (x + gap))^2 := (Real.sq_sqrt hxp).symm
      _ ≤ _ := by gcongr; linarith
  unfold endpointKernel
  exact ⟨by positivity, (inv_le_inv₀ (hg.trans_le h) hg).2 h⟩

theorem endpoint_log_remainder (gap eta : ℝ) (hg : 0 < gap) (he : gap ≤ eta) :
    |(∫ x in 0..eta, endpointKernel gap x) - Real.log (eta / gap) / 4| ≤ 1 := by
  have etaPos : 0 < eta := hg.trans_le he
  have hfirst := kernelIntegrable gap 0 gap hg (by norm_num) hg.le
  have hlast := kernelIntegrable gap gap eta hg hg.le he
  have hsmall : (∫ x in (0 : ℝ)..gap, endpointKernel gap x) ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ in 0..gap, gap⁻¹ := by
        apply intervalIntegral.integral_mono_on hg.le hfirst intervalIntegrable_const
        intro x hx
        exact (kernelSmall hg hx.1).2
      _ = 1 := by simp [hg.ne']
  have hsmall0 : 0 ≤ ∫ x in (0 : ℝ)..gap, endpointKernel gap x := by
    apply intervalIntegral.integral_nonneg hg.le
    intro x hx
    exact (kernelSmall hg hx.1).1
  have hlarge : (∫ x in gap..eta, endpointKernel gap x) ≤ (1 / 4 : ℝ) * Real.log (eta / gap) := by
    calc
      _ ≤ ∫ x : ℝ in gap..eta, (1 / 4 : ℝ) * x⁻¹ := by
        apply intervalIntegral.integral_mono_on he hlast
        · apply IntervalIntegrable.const_mul
          simpa only [add_zero] using inverseIntegrable 0 gap eta (by simpa using hg) he
        · intro x hx
          exact (kernelBounds hg (hg.trans_le hx.1)).2
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hg etaPos]
  have hlarge0 : (1 / 4 : ℝ) * Real.log ((eta + gap) / (gap + gap)) ≤
      ∫ x in gap..eta, endpointKernel gap x := by
    calc
      _ = ∫ x : ℝ in gap..eta, (1 / 4 : ℝ) * (x + gap)⁻¹ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹)]
        rw [integral_inv_of_pos (by positivity) (by positivity)]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on he
          ((inverseIntegrable gap gap eta (by positivity) he).const_mul _) hlast
        intro x hx
        exact (kernelBounds hg (hg.trans_le hx.1)).1
  have hratio : eta / gap ≤ 2 * ((eta + gap) / (gap + gap)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hg (by positivity)]
    nlinarith [mul_pos hg hg]
  have hlog := Real.log_le_log (div_pos etaPos hg) hratio
  have hpos : 0 < (eta + gap) / (gap + gap) := by positivity
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne'] at hlog
  have hlogTwo : Real.log 2 ≤ 1 := by
    have bound := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at bound
    exact bound
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hlast, abs_le]
  constructor <;> linarith

end EndpointTesting
