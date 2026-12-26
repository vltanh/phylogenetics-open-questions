module
public import YuleRates.AboveTransform
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

lemma above_n_quotient (e : ℝ → ℝ) (t : ℝ) :
    aboveN e t/aboveJ e t = Real.exp t*criticalV e t := by
  apply (div_eq_iff (Real.exp_ne_zero _)).2
  unfold aboveN aboveJ
  ring

lemma above_f_quotient (r : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    aboveF r e t/aboveJ e t = Real.exp (2*delta r*t)*criticalV e t := by
  have he : Real.exp t*Real.exp (-aboveKappa r*t) = Real.exp (2*delta r*t) := by
    rw [← Real.exp_add]
    congr 1
    unfold aboveKappa
    ring
  apply (div_eq_iff (Real.exp_ne_zero _)).2
  unfold aboveF aboveN aboveJ
  rw [← he]
  ring

lemma above_slow_branch (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (hk : 2*delta r < 1) :
    converges (fun t => Real.exp (2*delta r*t)*(1/3-e t))
      ((aboveA e)^2/(2*(1-2*delta r))) := by
  have hc : 0 < aboveKappa r := by unfold aboveKappa; linarith
  have H := damped_constant_limit (aboveF r e) (aboveForcing r x e) (aboveKappa r)
    (aboveJinf e*(aboveA e)^2/2) hc (above_f_derivative r x e h) (above_forcing_limit r hr x e h)
  have hj := above_j_limit r hr x e h
  have HD := H.div hj.2 hj.1.ne'
  unfold converges
  convert HD using 1
  · funext t
    exact (above_f_quotient r e t).symm
  · unfold aboveKappa
    field_simp [hj.1.ne']

lemma above_resonant_branch (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (hk : 2*delta r = 1) :
    converges (fun t => Real.exp t*(1/3-e t)/t) ((aboveA e)^2/2) := by
  have hk0 : aboveKappa r = 0 := by unfold aboveKappa; linarith
  have hd : ∀ t ≥ 0, HasDerivAt (aboveN e) (aboveForcing r x e t) t := by
    intro t ht
    simpa [hk0] using above_n_derivative r x e h t ht
  have H := derivative_linear_growth (aboveN e) (aboveForcing r x e)
    (aboveJinf e*(aboveA e)^2/2) hd (above_forcing_limit r hr x e h)
  have hj := above_j_limit r hr x e h
  have HD := H.div hj.2 hj.1.ne'
  unfold converges
  convert HD using 1
  · funext t
    simp only [Pi.div_apply]
    rw [div_right_comm,above_n_quotient]
    rfl
  · field_simp [hj.1.ne']

lemma above_fast_integrable (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (hk : 1 < 2*delta r) :
    ∃ T : ℝ, 0 ≤ T ∧ IntegrableOn (fun t => Real.exp (aboveKappa r*t)*aboveForcing r x e t) (Ioi T) := by
  let K := aboveJinf e*(aboveA e)^2/2
  have hK : 0 < K := by dsimp [K,aboveJinf,aboveA]; positivity
  have H := (above_forcing_limit r hr x e h).norm.eventually
    (gt_mem_nhds (show ‖K‖ < K+1 by rw [Real.norm_eq_abs,abs_of_pos hK]; linarith))
  obtain ⟨S,hS⟩ := eventually_atTop.1 H
  let T := max S 0
  have hT : 0 ≤ T := le_max_right _ _
  have hc : 0 < -aboveKappa r := by unfold aboveKappa; linarith
  refine ⟨T,hT,?_⟩
  apply integrable_exp_bound _ T (-aboveKappa r) ((K+1)*Real.exp (aboveKappa r*T)) hc
  · intro t ht
    have ht0 := hT.trans ht.out.le
    have hj := (above_j_derivative r x e h t ht0).continuousAt
    have hx := (h.dx t ht0).continuousAt
    unfold aboveForcing aboveX
    fun_prop
  · intro t ht
    have hbound : |aboveForcing r x e t| < K+1 := by
      simpa only [Real.norm_eq_abs] using hS t ((le_max_left _ _).trans ht.le)
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (aboveKappa r*t)*|aboveForcing r x e t| ≤ Real.exp (aboveKappa r*t)*(K+1) :=
        mul_le_mul_of_nonneg_left hbound.le (Real.exp_pos _).le
      _ = (K+1)*Real.exp (aboveKappa r*T)*Real.exp (-(-aboveKappa r)*(t-T)) := by
        rw [mul_assoc,← Real.exp_add]
        rw [show aboveKappa r*T+-(-aboveKappa r)*(t-T) = aboveKappa r*t by ring]
        ring

lemma above_fast_branch (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (hk : 1 < 2*delta r) :
    ∃ B : ℝ, 0 < B ∧ converges (fun t => Real.exp t*(1/3-e t)) B := by
  obtain ⟨T,hT,hi⟩ := above_fast_integrable r hr x e h hk
  obtain ⟨L,hL⟩ := integrable_derivative_limit (aboveN e) _ T
    (fun t ht => above_n_derivative r x e h t (hT.trans ht.le)) hi
  have hm : MonotoneOn (aboveN e) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (above_n_derivative r x e h t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (above_n_derivative r x e h t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(above_n_derivative r x e h t ht.le).deriv]
      unfold aboveForcing aboveJ
      positivity
  have hLpos : 0 < L := by
    have hh : (1/3:ℝ) ≤ L := ge_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      simpa only [above_n_initial r x e h] using hm (by simp) ht ht)
    linarith
  have hj := above_j_limit r hr x e h
  refine ⟨L/aboveJinf e,div_pos hLpos hj.1,?_⟩
  unfold converges
  exact (hL.div hj.2 hj.1.ne').congr' (Eventually.of_forall (above_n_quotient e))

end YuleRates
