module
public import YuleRates.Equilibrium
public import YuleRates.Growth
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

def criticalV (e : ℝ → ℝ) (t : ℝ) := 1/3-e t
def criticalR (x : ℝ → ℝ) (t : ℝ) := 1/(x t)^2
def criticalW (x e : ℝ → ℝ) (t : ℝ) := criticalV e t*criticalR x t

lemma critical_positive (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) :
    0 < x t ∧ 0 < criticalV e t ∧ criticalV e t ≤ 1/3 ∧
      0 < criticalR x t ∧ 0 < criticalW x e t := by
  have hx := bias_positive (1/6) x e h t ht
  have he := tie_lt_third (1/6) x e h t ht
  have hn := (h.probabilities t ht).1
  have hv : 0 < criticalV e t := by unfold criticalV; linarith
  have hR : 0 < criticalR x t := one_div_pos.2 (sq_pos_of_pos hx)
  exact ⟨hx,hv,by unfold criticalV; linarith,hR,mul_pos hv hR⟩

lemma critical_initial (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    criticalV e 0 = 1/3 ∧ criticalR x 0 = 1 ∧ criticalW x e 0 = 1/3 := by
  simp [criticalV,criticalR,criticalW,h.x0,h.e0]

lemma critical_x_derivative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x (-criticalV e t*x t) t := by
  convert h.dx t ht using 1
  simp only [biasFlow,criticalV]
  ring

lemma critical_v_derivative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (criticalV e) (-criticalV e t-3*(criticalV e t)^2/2+(x t)^2/2) t := by
  convert (h.de t ht).const_sub (1/3) using 1 <;>
    first | rfl | (dsimp only [criticalV,tieFlow]; ring)

lemma critical_r_derivative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (criticalR x) (2*criticalW x e t) t := by
  have hx := critical_x_derivative x e h t ht
  have hn := (critical_positive x e h t ht).1.ne'
  convert (hx.pow 2).inv (pow_ne_zero 2 hn) using 1 <;>
    first | rfl | (funext s; simp [criticalR,one_div]) |
      (dsimp only [criticalW,criticalR]; (try simp only [Pi.pow_apply]); field_simp [hn] <;> ring)

lemma critical_w_derivative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (criticalW x e) (1/2-(1-criticalV e t/2)*criticalW x e t) t := by
  have hn := (critical_positive x e h t ht).1.ne'
  convert (critical_v_derivative x e h t ht).mul (critical_r_derivative x e h t ht) using 1 <;>
    first | rfl | (dsimp only [criticalW,criticalR]; (try simp only [Pi.pow_apply]); field_simp [hn] <;> ring)

lemma critical_v_limit (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    Tendsto (criticalV e) atTop (nhds 0) := by
  have he := (critical_and_above_limits (1/6) le_rfl x e h).2
  change Tendsto (fun t => 1/3-e t) atTop (nhds 0)
  convert he.const_sub (1/3) using 1 <;> first | rfl | norm_num

lemma critical_w_limit (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    Tendsto (criticalW x e) atTop (nhds (1/2)) := by
  have hf : ∀ t ≥ 0, HasDerivAt (fun t => criticalW x e t-1/2)
      (-(1-criticalV e t/2)*(criticalW x e t-1/2)+criticalV e t/4) t := by
    intro t ht
    convert (critical_w_derivative x e h t ht).sub_const (1/2) using 1 <;> first | rfl | ring
  have H := damped_converges_zero (fun t => 1-criticalV e t/2) (fun t => criticalV e t/4)
    (fun t => criticalW x e t-1/2) (5/6) (by norm_num) hf
    (fun t ht => by linarith [(critical_positive x e h t ht).2.2.1])
    (by simpa only [zero_div] using (critical_v_limit x e h).div_const 4)
  convert H.add_const (1/2) using 1
  · funext t
    ring
  · norm_num

lemma critical_r_linear (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    Tendsto (fun t => criticalR x t/t) atTop (nhds 1) := by
  apply derivative_linear_growth (criticalR x) (fun t => 2*criticalW x e t) 1
    (critical_r_derivative x e h)
  convert tendsto_const_nhds.mul (critical_w_limit x e h) using 1 <;> norm_num

lemma critical_w_bounded (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) : criticalW x e t ≤ 2 := by
  have H := damped_bound (fun u => 1-criticalV e u/2) (fun _ => 1/2) (criticalW x e)
    (5/6) 1 0 t (by norm_num) (by norm_num) ht
    (fun u hu => by convert critical_w_derivative x e h u hu using 1 <;> first | rfl | ring)
    (fun u hu => by linarith [(critical_positive x e h u hu).2.2.1]) (by intro; norm_num)
  have h0 := (critical_initial x e h).2.2
  rw [h0] at H
  have he : Real.exp (-(5/6*t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hw := (critical_positive x e h t ht).2.2.2.2
  rw [abs_of_pos hw] at H
  norm_num at H
  nlinarith

end YuleRates
