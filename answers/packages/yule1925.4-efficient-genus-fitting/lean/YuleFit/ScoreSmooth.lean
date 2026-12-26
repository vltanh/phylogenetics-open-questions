module
public import YuleFit.ProbabilitySmooth
public import YuleFit.StartInverse
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology

lemma cutoff_time_gradient (t : ℝ) : HasDerivAt cutoff (-Real.log 2*cutoff t) t := by
  have d := HasDerivAt.const_rpow (by norm_num : (0:ℝ)<2) ((hasDerivAt_id t).neg)
  convert d using 1
  · rfl
  · dsimp [cutoff]
    ring

def parameterProbability (q : ℝ × ℝ) (k : ℕ) := prob (cutoff q.1) (1/q.2) k
def parameterLogProbability (q : ℝ × ℝ) (k : ℕ) := Real.log (parameterProbability q k)

lemma probability_parameter_contDiffAt (n : ℕ∞) (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => parameterProbability q k) (t,ρ) := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have params : ContDiffAt ℝ n parameterCoordinates (t,ρ) := by
    unfold parameterCoordinates cutoff
    fun_prop (disch := positivity)
  exact (probability_joint_contDiffAt n _ _ ha hb k).comp (t,ρ) params

lemma log_probability_contDiffAt (n : ℕ∞) (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => parameterLogProbability q k) (t,ρ) := by
  exact (probability_parameter_contDiffAt n t ρ ht hρ k).log
    (prob_positive_core _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k).ne'

lemma log_probability_time_gradient (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (k : ℕ) :
    HasDerivAt (fun x => parameterLogProbability (x,ρ) k) (rateScore t ρ k 0) t := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  have probabilityDerivative := (score_gradient_core _ _ ha hb hθ k).1.comp t (cutoff_time_gradient t)
  have logs := probabilityDerivative.log (prob_positive_core _ _ ha hb hθ k).ne'
  convert logs using 1
  · rfl
  · change (-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k=
      (partialA (cutoff t) (1/ρ) k*(-Real.log 2*cutoff t))/prob (cutoff t) (1/ρ) k
    ring

lemma log_probability_ratio_gradient (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (k : ℕ) :
    HasDerivAt (fun x => parameterLogProbability (t,x) k) (rateScore t ρ k 1) ρ := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  have reciprocal : HasDerivAt (fun x : ℝ => 1/x) (-1/ρ^2) ρ := by
    simpa only [one_div,id_eq,Pi.inv_def] using (hasDerivAt_id ρ).inv hρ.ne'
  have probabilityDerivative := (score_gradient_core _ _ ha hb hθ k).2.comp ρ reciprocal
  have logs := probabilityDerivative.log (prob_positive_core _ _ ha hb hθ k).ne'
  convert logs using 1
  · rfl
  · change -partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k=
      (partialShape (cutoff t) (1/ρ) k*(-1/ρ^2))/prob (cutoff t) (1/ρ) k
    ring

lemma log_probability_fderiv_axes (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (k : ℕ) :
    (fderiv ℝ (fun q => parameterLogProbability q k) (t,ρ)) (1,0)=rateScore t ρ k 0 ∧
    (fderiv ℝ (fun q => parameterLogProbability q k) (t,ρ)) (0,1)=rateScore t ρ k 1 := by
  have d := (log_probability_contDiffAt 1 t ρ ht hρ k).differentiableAt_one.hasFDerivAt
  constructor
  · have path := d.comp_hasDerivAt (f := fun x => (x,ρ)) t
      (by simpa only [id_eq] using (hasDerivAt_id t).prodMk (hasDerivAt_const t ρ))
    exact path.unique (log_probability_time_gradient t ρ ht hρ k)
  · have path := d.comp_hasDerivAt (f := fun x => (t,x)) ρ
      (by simpa only [id_eq] using (hasDerivAt_const ρ t).prodMk (hasDerivAt_id ρ))
    exact path.unique (log_probability_ratio_gradient t ρ ht hρ k)

lemma rate_score_coordinate_contDiffAt (n : ℕ∞) (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ)
    (k : ℕ) (i : Fin 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => rateScore q.1 q.2 k i) (t,ρ) := by
  have dl : ContDiffAt ℝ n (fderiv ℝ (fun q => parameterLogProbability q k)) (t,ρ) :=
    (log_probability_contDiffAt (n+1) t ρ ht hρ k).fderiv_right (by simp)
  have neighborhood : ∀ᶠ q : ℝ × ℝ in nhds (t,ρ),0<q.1 ∧ 0<q.2 :=
    prod_mem_nhds (Ioi_mem_nhds ht) (Ioi_mem_nhds hρ)
  fin_cases i
  · have h := dl.clm_apply (show ContDiffAt ℝ n (fun _ : ℝ × ℝ => ((1:ℝ),0)) (t,ρ) by fun_prop)
    apply h.congr_of_eventuallyEq
    filter_upwards [neighborhood] with q hq
    exact (log_probability_fderiv_axes q.1 q.2 hq.1 hq.2 k).1.symm
  · have h := dl.clm_apply (show ContDiffAt ℝ n (fun _ : ℝ × ℝ => ((0:ℝ),1)) (t,ρ) by fun_prop)
    apply h.congr_of_eventuallyEq
    filter_upwards [neighborhood] with q hq
    exact (log_probability_fderiv_axes q.1 q.2 hq.1 hq.2 k).2.symm

end YuleFit
