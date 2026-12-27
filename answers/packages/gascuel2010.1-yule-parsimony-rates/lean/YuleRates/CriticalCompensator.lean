module
public import YuleRates.CriticalEstimates
public import YuleRates.Tails
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

def criticalH (x e : ℝ → ℝ) (t : ℝ) :=
  criticalR x t+2*criticalW x e t-t-Real.log (criticalR x t)/4
def criticalPhi (x e : ℝ → ℝ) (t : ℝ) :=
  criticalW x e t*(criticalW x e t-1/2)/criticalR x t

lemma critical_h_derivative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (criticalH x e) (criticalPhi x e t) t := by
  have hR := critical_r_derivative x e h t ht
  have hW := critical_w_derivative x e h t ht
  have hn := (critical_positive x e h t ht).2.2.2.1.ne'
  have H := (((hR.add (hW.const_smul 2)).sub (hasDerivAt_id t)).sub ((hR.log hn).div_const 4))
  convert H using 1 <;>
    first | rfl |
      (funext s; simp only [criticalH,Pi.smul_apply,smul_eq_mul,id_eq,Pi.add_apply,Pi.sub_apply] <;> ring) |
      (dsimp only [criticalPhi,criticalW]; field_simp [hn] <;> ring)

lemma critical_phi_bound (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (T M t : ℝ) (hT : 2 ≤ T) (ht : T ≤ t)
    (hR : t/2 ≤ criticalR x t) (hQ : |criticalQ x e t| ≤ M) :
    |criticalPhi x e t| ≤ 4*M/t^2 := by
  have htp : 0 < t := by linarith
  have hp := critical_positive x e h t htp.le
  have hw := critical_w_bounded x e h t htp.le
  have hqp : |criticalW x e t-1/2| ≤ M/t := by
    apply (le_div_iff₀ htp).2
    dsimp only [criticalQ] at hQ
    rw [abs_mul,abs_of_pos (show 0 < t+1 by linarith)] at hQ
    nlinarith [abs_nonneg (criticalW x e t-1/2)]
  calc
    |criticalPhi x e t| = criticalW x e t*|criticalW x e t-1/2|/criticalR x t := by
      unfold criticalPhi
      rw [abs_div,abs_mul,abs_of_pos hp.2.2.2.2,abs_of_pos hp.2.2.2.1]
    _ ≤ (2*|criticalW x e t-1/2|)/criticalR x t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) hp.2.2.2.1.le
    _ ≤ (2*|criticalW x e t-1/2|)/(t/2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos htp) hR
    _ = 4*|criticalW x e t-1/2|/t := by field_simp [htp.ne'] <;> ring
    _ ≤ (4*(M/t))/t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqp (by norm_num)) htp.le
    _ = 4*M/t^2 := by field_simp [htp.ne'] <;> ring

lemma critical_compensator_limit (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    ∃ L : ℝ, Tendsto (criticalH x e) atTop (nhds L) := by
  obtain ⟨T,M,hT,hM,hB⟩ := critical_quantitative x e h
  have hc : ContinuousOn (criticalPhi x e) (Ioi T) := by
    intro t ht
    have ht0 : 0 ≤ t := by have := ht.out; linarith
    have hW := (critical_w_derivative x e h t ht0).continuousAt
    have hR := (critical_r_derivative x e h t ht0).continuousAt
    have hn := (critical_positive x e h t ht0).2.2.2.1.ne'
    unfold criticalPhi
    fun_prop
  have hint : IntegrableOn (criticalPhi x e) (Ioi T) :=
    integrable_square_bound (criticalPhi x e) T (4*M) (by linarith) hc
      (fun t ht => critical_phi_bound x e h T M t hT ht.le (hB t ht.le).1 (hB t ht.le).2)
  exact integrable_derivative_limit (criticalH x e) (criticalPhi x e) T
    (fun t ht => critical_h_derivative x e h t (by linarith)) hint

end YuleRates
