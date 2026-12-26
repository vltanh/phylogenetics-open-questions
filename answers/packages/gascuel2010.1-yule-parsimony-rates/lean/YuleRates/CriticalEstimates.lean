module
public import YuleRates.CriticalODE
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

def criticalQ (x e : ℝ → ℝ) (t : ℝ) := (t+1)*(criticalW x e t-1/2)

lemma critical_tail (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t ≥ T, t/2 ≤ criticalR x t ∧ (t+1)*criticalV e t ≤ 8 := by
  have hh := (critical_r_linear x e h).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  obtain ⟨T,hT⟩ := eventually_atTop.1 hh
  let T0 := max T 2
  refine ⟨T0,le_max_right _ _,?_⟩
  intro t ht
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
  have htp : 0 < t := by linarith
  have hr := hT t ((le_max_left _ _).trans ht)
  have hR : t/2 ≤ criticalR x t := by
    have hm := (lt_div_iff₀ htp).1 hr
    linarith
  refine ⟨hR,?_⟩
  have hp := critical_positive x e h t htp.le
  have hw := critical_w_bounded x e h t htp.le
  change criticalV e t*criticalR x t ≤ 2 at hw
  have hm := mul_nonneg hp.2.1.le (sub_nonneg.mpr hR)
  nlinarith [hp.2.2.1]

lemma critical_q_derivative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e)
    (t : ℝ) (ht : 0 ≤ t) (htn : t+1 ≠ 0) :
    HasDerivAt (criticalQ x e)
      (-(1-criticalV e t/2-1/(t+1))*criticalQ x e t+(t+1)*criticalV e t/4) t := by
  have hh := ((hasDerivAt_id t).add_const 1).mul
    ((critical_w_derivative x e h t ht).sub_const (1/2))
  convert hh using 1 <;>
    first | rfl | (funext s; simp only [criticalQ,id_eq,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]) |
      (dsimp only [criticalQ]; simp only [id_eq]; field_simp [htn] <;> ring)

lemma critical_quantitative (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    ∃ T M : ℝ, 2 ≤ T ∧ 0 < M ∧ ∀ t ≥ T,
      t/2 ≤ criticalR x t ∧ |criticalQ x e t| ≤ M := by
  obtain ⟨T,hT,hTail⟩ := critical_tail x e h
  let M := |criticalQ x e T|+6
  refine ⟨T,M,hT,by dsimp [M]; positivity,?_⟩
  intro t ht
  refine ⟨(hTail t ht).1,?_⟩
  have H := damped_uniform_bound (fun u => 1-criticalV e u/2-1/(u+1))
    (fun u => (u+1)*criticalV e u/4) (criticalQ x e) (1/2) 3 T t
    (by norm_num) (by norm_num) ht
    (fun u hu => critical_q_derivative x e h u (by linarith) (by linarith))
    (fun u hu => ?_) (fun u hu => ?_)
  · dsimp only [M]
    linarith [H]
  · have hu2 : 2 ≤ u := hT.trans hu
    have hp := critical_positive x e h u (by linarith)
    have hrec : 1/(u+1) ≤ (1/3:ℝ) := (div_le_iff₀ (show 0 < u+1 by linarith)).2 (by linarith)
    linarith [hp.2.2.1]
  · have hu2 : 2 ≤ u := hT.trans hu
    have hp := critical_positive x e h u (by linarith)
    have hnonneg : 0 ≤ (u+1)*criticalV e u/4 :=
      div_nonneg (mul_nonneg (by linarith) hp.2.1.le) (by norm_num)
    rw [abs_of_nonneg hnonneg]
    have hh := (hTail u hu).2
    linarith

end YuleRates
