module
public import YuleFit.MomentCurve
public import YuleFit.MeanSmooth
public import YuleFit.ResponseJacobian
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

lemma mean_jac_positive_core (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    0 < meanJac a θ := by
  unfold meanJac
  apply mul_pos (Real.rpow_pos_of_pos ha _)
  have positive (u : ℝ) (hu : u ∈ Set.Ioo a 1) : 0 < weight θ u * (1/a^2-1/u^2) := by
    have h0 := ha.trans hu.1
    apply mul_pos
    · unfold weight; have l := Real.log_neg h0 hu.2
      nlinarith [mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos h0 θ) l]
    · apply sub_pos.mpr
      exact one_div_lt_one_div_of_lt (by positivity) (sq_lt_sq' (by linarith) hu.1)
  apply intervalIntegral.integral_pos hb
  · apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 : 0<u := ha.trans_le hu.1
    have power : ContinuousAt (fun x : ℝ => x^θ) u := continuousAt_id.rpow_const (Or.inl hu0.ne')
    have logs : ContinuousAt Real.log u := continuousAt_id.log hu0.ne'
    have reciprocal : ContinuousAt (fun x : ℝ => 1/x^2) u :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0.ne')
    simpa only [weight,Pi.mul_def,Pi.sub_def,Pi.neg_def] using (power.neg.mul logs).mul (continuousAt_const.sub reciprocal)
  · intro u hu
    by_cases one : u=1
    · simp [one,weight]
    · exact (positive u ⟨hu.1,lt_of_le_of_ne hu.2 one⟩).le
  · refine ⟨(a+1)/2,⟨by linarith,by linarith⟩,?_⟩
    exact positive _ ⟨by linarith,by linarith⟩


lemma moment_curve_gradient (f θ : ℝ) (hf : 0<f) (hf1 : f<1)
    (hθ : 0<θ) (hs : θ < momentShapeBound f) :
    HasDerivAt (momentCurveMean f)
      (meanJac (momentCutoff f θ) θ/(momentCutoff f θ)^θ) θ := by
  let a := momentCutoff f θ
  obtain ⟨ha,hb⟩ := moment_cutoff_valid f θ hf hf1 hθ hs
  have cutoff := moment_cutoff_gradient f θ hf1 hθ.le hs
  let dA := -(1-f)*(1/(1+θ))*(momentBase f θ)^(1/(1+θ)-1)+
    (-1/(1+θ)^2)*(momentBase f θ)^(1/(1+θ))*Real.log (momentBase f θ)
  have cutoff' : HasDerivAt (momentCutoff f) dA θ := cutoff
  have sing := singleton_path_gradient a θ ha hb hθ (momentCutoff f) dA rfl cutoff'
  have const : HasDerivAt (fun _ : ℝ => f) (a^θ*dA+(∫ u in a..1,weight θ u)) θ := by
    apply sing.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hθ hs] with x hx
    exact (moment_cutoff_singleton f x hf1 hx.1.le hx.2).symm
  have zero := const.unique (hasDerivAt_const θ f)
  have m := mean_path_gradient a θ ha hb (momentCutoff f) dA rfl cutoff'
  change HasDerivAt (momentCurveMean f) _ θ at m
  convert m using 1
  have det := moment_jacobian_det a θ ha hb
  rw [originalMomentJacobian,Matrix.det_fin_two_of] at det
  change meanJac a θ/a^θ=(-a^θ/a^2)*dA+(∫ u in a..1,u^(θ-2)*Real.log u)
  apply (div_eq_iff (Real.rpow_pos_of_pos ha θ).ne').mpr
  rw [← det]
  have iw : (∫ u in a..1,weight θ u)=-a^θ*dA := by linarith [zero]
  rw [iw]
  ring

lemma moment_curve_strictMono (f : ℝ) (hf : 0<f) (hf1 : f<1) :
    StrictMonoOn (momentCurveMean f) (Set.Ioo 0 (momentShapeBound f)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro θ hθ
    exact (moment_curve_gradient f θ hf hf1 hθ.1 hθ.2).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    rw [(moment_curve_gradient f θ hf hf1 hθ.1 hθ.2).deriv]
    obtain ⟨ha,hb⟩ := moment_cutoff_valid f θ hf hf1 hθ.1 hθ.2
    exact div_pos (mean_jac_positive_core _ _ ha hb) (Real.rpow_pos_of_pos ha _)

end YuleFit
