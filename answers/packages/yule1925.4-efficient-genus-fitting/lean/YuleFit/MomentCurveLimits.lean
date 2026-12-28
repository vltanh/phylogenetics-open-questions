module
public import YuleFit.MomentCurveMonotone
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

lemma moment_cutoff_zero (f : ℝ) : momentCutoff f 0=f := by
  simp [momentCutoff,momentBase]

lemma moment_base_bound (f : ℝ) (hf1 : f<1) : momentBase f (momentShapeBound f)=0 := by
  unfold momentBase momentShapeBound
  field_simp
  ring

lemma moment_cutoff_bound (f : ℝ) (hf : 0<f) (hf1 : f<1) :
    momentCutoff f (momentShapeBound f)=0 := by
  unfold momentCutoff
  rw [moment_base_bound f hf1]
  exact Real.zero_rpow (ne_of_gt (by positivity [moment_bound_positive f hf hf1] : 0<1/(1+momentShapeBound f)))

lemma moment_cutoff_continuous_bound (f : ℝ) (hf : 0<f) (hf1 : f<1) :
    ContinuousAt (momentCutoff f) (momentShapeBound f) := by
  have hs := moment_bound_positive f hf hf1
  have base : ContinuousAt (momentBase f) (momentShapeBound f) := by unfold momentBase; fun_prop
  have exponent : ContinuousAt (fun x : ℝ => 1/(1+x)) (momentShapeBound f) := by
    fun_prop (disch := positivity)
  exact base.rpow exponent (Or.inr (by positivity : 0<1/(1+momentShapeBound f)))

lemma moment_mean_zero (f : ℝ) (hf : 0<f) : momentCurveMean f 0=1/f := by
  rw [momentCurveMean,moment_cutoff_zero,meanSize,if_neg (by norm_num : (0:ℝ)≠1)]
  norm_num only [zero_sub,Real.rpow_neg_one]
  ring

lemma moment_curve_left_limit (f : ℝ) (hf : 0<f) (hf1 : f<1) :
    Tendsto (momentCurveMean f) (nhdsWithin 0 (Set.Ioo 0 (momentShapeBound f))) (nhds (1/f)) := by
  have cut := moment_cutoff_continuousAt f 0 hf1 le_rfl (moment_bound_positive f hf hf1)
  have mean := (mean_joint_differentiableAt f 0 hf hf1).continuousAt
  have mean' : ContinuousAt (fun q : ℝ × ℝ => meanSize q.1 q.2) (momentCutoff f 0,0) := by
    rw [moment_cutoff_zero]; exact mean
  have comp := mean'.comp (f := fun x => (momentCutoff f x,x))
    (by simpa only [id_eq] using cut.prodMk continuousAt_id)
  change ContinuousAt (momentCurveMean f) 0 at comp
  rw [← moment_mean_zero f hf]
  exact comp.tendsto.mono_left nhdsWithin_le_nhds

lemma moment_curve_right_finite (f : ℝ) (hf : 0<f) (hf1 : f<1)
    (hs : 1< momentShapeBound f) :
    Tendsto (momentCurveMean f) (nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f)))
      (nhds (momentShapeBound f/(momentShapeBound f-1))) := by
  let l := nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f))
  have cut : Tendsto (momentCutoff f) l (nhds 0) := by
    rw [← moment_cutoff_bound f hf hf1]
    exact (moment_cutoff_continuous_bound f hf hf1).tendsto.mono_left nhdsWithin_le_nhds
  have shape : Tendsto (fun x : ℝ => x) l (nhds (momentShapeBound f)) := nhdsWithin_le_nhds
  have power := cut.rpow (shape.sub_const 1) (Or.inr (sub_pos.mpr hs))
  rw [Real.zero_rpow (sub_pos.mpr hs).ne'] at power
  have quotient := (shape.sub power).div (shape.sub_const 1) (sub_pos.mpr hs).ne'
  simp only [sub_zero] at quotient
  apply quotient.congr'
  filter_upwards [shape.eventually (Ioi_mem_nhds hs)] with x hx
  exact (if_neg (by linarith : x≠1) : meanSize (momentCutoff f x) x=_).symm

/-- The exponential inequality used in the manuscript at the shape-one endpoint. -/
lemma mean_log_lower_bound (a θ : ℝ) (ha : 0<a) (hθ : θ<1) :
    1-Real.log a≤ meanSize a θ := by
  have expBound := Real.add_one_le_exp ((θ-1)*Real.log a)
  rw [mul_comm (θ-1) (Real.log a),← Real.rpow_def_of_pos ha] at expBound
  rw [meanSize,if_neg hθ.ne]
  apply (le_div_iff_of_neg (sub_neg.mpr hθ)).mpr
  nlinarith

lemma moment_curve_right_infinite (f : ℝ) (hf : 0<f) (hf1 : f<1)
    (hs : momentShapeBound f≤1) :
    Tendsto (momentCurveMean f) (nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f))) atTop := by
  let l := nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f))
  have cut : Tendsto (momentCutoff f) l (nhds 0) := by
    rw [← moment_cutoff_bound f hf hf1]
    exact (moment_cutoff_continuous_bound f hf hf1).tendsto.mono_left nhdsWithin_le_nhds
  have cutpos : Tendsto (momentCutoff f) l (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨cut,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (moment_cutoff_valid f x hf hf1 hx.1 hx.2).1
  have logs := Real.tendsto_log_nhdsGT_zero.comp cutpos
  have lower : Tendsto (fun x => 1-Real.log (momentCutoff f x)) l atTop :=
    by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        tendsto_atTop_add_const_left l 1 (tendsto_neg_atBot_atTop.comp logs)
  apply tendsto_atTop_mono' l _ lower
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mean_log_lower_bound _ _ (moment_cutoff_valid f x hf hf1 hx.1 hx.2).1 (hx.2.trans_le hs)

end YuleFit
