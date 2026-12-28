module
public import YuleFit.LogBounds
public import YuleFit.ScoreSmooth
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

def coordinateScale (q : ℝ × ℝ) : Vec := ![-Real.log 2*cutoff q.1,-1/q.2^2]
def coordinateScale2 (q : ℝ × ℝ) : Vec := ![(Real.log 2)^2*cutoff q.1,2/q.2^3]
def coordinateScale3 (q : ℝ × ℝ) : Vec := ![-(Real.log 2)^3*cutoff q.1,-6/q.2^4]

lemma coordinate_scale_contDiffAt (n : ℕ∞) (t ρ : ℝ) (hρ : 0 < ρ) (i : Fin 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => coordinateScale q i) (t,ρ) ∧
    ContDiffAt ℝ n (fun q : ℝ × ℝ => coordinateScale2 q i) (t,ρ) ∧
    ContDiffAt ℝ n (fun q : ℝ × ℝ => coordinateScale3 q i) (t,ρ) := by
  fin_cases i
  · change ContDiffAt ℝ n (fun q : ℝ × ℝ => -Real.log 2*cutoff q.1) (t,ρ) ∧
      ContDiffAt ℝ n (fun q : ℝ × ℝ => (Real.log 2)^2*cutoff q.1) (t,ρ) ∧
      ContDiffAt ℝ n (fun q : ℝ × ℝ => -(Real.log 2)^3*cutoff q.1) (t,ρ)
    unfold cutoff
    exact ⟨by fun_prop (disch := norm_num),by fun_prop (disch := norm_num),by fun_prop (disch := norm_num)⟩
  · change ContDiffAt ℝ n (fun q : ℝ × ℝ => -1/q.2^2) (t,ρ) ∧
      ContDiffAt ℝ n (fun q : ℝ × ℝ => 2/q.2^3) (t,ρ) ∧
      ContDiffAt ℝ n (fun q : ℝ × ℝ => -6/q.2^4) (t,ρ)
    exact ⟨by fun_prop (disch := positivity),by fun_prop (disch := positivity),by fun_prop (disch := positivity)⟩

lemma coordinate_scale_fderiv (t ρ : ℝ) (hρ : 0 < ρ) (i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => coordinateScale q j) (t,ρ)) (pairAxis i)=
      if i=j then coordinateScale2 (t,ρ) j else 0 := by
  have time : HasDerivAt (fun x => -Real.log 2*cutoff x) ((Real.log 2)^2*cutoff t) t := by
    convert (cutoff_time_gradient t).const_mul (-Real.log 2) using 1 <;> ring
  have ratio : HasDerivAt (fun x : ℝ => -1/x^2) (2/ρ^3) ρ := by
    convert ((hasDerivAt_id ρ).pow 2).inv (pow_ne_zero 2 hρ.ne') |>.const_mul (-1) using 1
    · funext x
      simp only [Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,id_eq,div_eq_mul_inv]
    · dsimp
      field_simp
      <;> ring
  have ax0 := fderiv_pair_axes (fun q : ℝ × ℝ => coordinateScale q 0) (t,ρ) _ _
    (coordinate_scale_contDiffAt 1 t ρ hρ 0).1.differentiableAt_one time (by
      change HasDerivAt (fun _ : ℝ => -Real.log 2*cutoff t) 0 ρ
      exact hasDerivAt_const _ _)
  have ax1 := fderiv_pair_axes (fun q : ℝ × ℝ => coordinateScale q 1) (t,ρ) _ _
    (coordinate_scale_contDiffAt 1 t ρ hρ 1).1.differentiableAt_one (by
      change HasDerivAt (fun _ : ℝ => -1/ρ^2) 0 t
      exact hasDerivAt_const _ _) ratio
  fin_cases i <;> fin_cases j
  · exact ax0.1
  · exact ax1.1
  · exact ax0.2
  · exact ax1.2

lemma coordinate_scale2_fderiv (t ρ : ℝ) (hρ : 0 < ρ) (i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => coordinateScale2 q j) (t,ρ)) (pairAxis i)=
      if i=j then coordinateScale3 (t,ρ) j else 0 := by
  have time : HasDerivAt (fun x => (Real.log 2)^2*cutoff x) (-(Real.log 2)^3*cutoff t) t := by
    convert (cutoff_time_gradient t).const_mul ((Real.log 2)^2) using 1 <;> ring
  have ratio : HasDerivAt (fun x : ℝ => 2/x^3) (-6/ρ^4) ρ := by
    convert ((hasDerivAt_id ρ).pow 3).inv (pow_ne_zero 3 hρ.ne') |>.const_mul 2 using 1
    · funext x
      simp only [Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,id_eq,div_eq_mul_inv]
    · dsimp
      field_simp
      <;> ring
  have ax0 := fderiv_pair_axes (fun q : ℝ × ℝ => coordinateScale2 q 0) (t,ρ) _ _
    (coordinate_scale_contDiffAt 1 t ρ hρ 0).2.1.differentiableAt_one time (by
      change HasDerivAt (fun _ : ℝ => (Real.log 2)^2*cutoff t) 0 ρ
      exact hasDerivAt_const _ _)
  have ax1 := fderiv_pair_axes (fun q : ℝ × ℝ => coordinateScale2 q 1) (t,ρ) _ _
    (coordinate_scale_contDiffAt 1 t ρ hρ 1).2.1.differentiableAt_one (by
      change HasDerivAt (fun _ : ℝ => 2/ρ^3) 0 t
      exact hasDerivAt_const _ _) ratio
  fin_cases i <;> fin_cases j
  · exact ax0.1
  · exact ax1.1
  · exact ax0.2
  · exact ax1.2

lemma parameter_coordinates_contDiffAt (n : ℕ∞) (t ρ : ℝ) (hρ : 0 < ρ) :
    ContDiffAt ℝ n parameterCoordinates (t,ρ) := by
  unfold parameterCoordinates cutoff
  fun_prop (disch := positivity)

lemma parameter_coordinates_fderiv_axis (t ρ : ℝ) (hρ : 0 < ρ) (i : Fin 2) :
    (fderiv ℝ parameterCoordinates (t,ρ)) (pairAxis i)=coordinateScale (t,ρ) i • pairAxis i := by
  have ratio : HasDerivAt (fun x : ℝ => 1/x) (-1/ρ^2) ρ := by
    simpa only [one_div,Pi.inv_def,id_eq] using (hasDerivAt_id ρ).inv hρ.ne'
  have time : HasDerivAt (fun x : ℝ => parameterCoordinates (x,ρ)) (-Real.log 2*cutoff t,0) t := by
    exact (cutoff_time_gradient t).prodMk (hasDerivAt_const t (1/ρ))
  have shape : HasDerivAt (fun x : ℝ => parameterCoordinates (t,x)) (0,-1/ρ^2) ρ := by
    exact (hasDerivAt_const ρ (cutoff t)).prodMk ratio
  have axes := fderiv_pair_axes parameterCoordinates (t,ρ) _ _
    (parameter_coordinates_contDiffAt 1 t ρ hρ).differentiableAt_one time shape
  fin_cases i
  · simpa only [pairAxis,coordinateScale,Matrix.cons_val_zero,Fin.zero_eta,if_true,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero] using axes.1
  · simpa [pairAxis,coordinateScale] using axes.2

lemma parameter_comp_fderiv_axis (f : ℝ × ℝ → ℝ) (t ρ : ℝ) (hρ : 0 < ρ)
    (hf : DifferentiableAt ℝ f (parameterCoordinates (t,ρ))) (i : Fin 2) :
    (fderiv ℝ (fun q => f (parameterCoordinates q)) (t,ρ)) (pairAxis i)=
      coordinateScale (t,ρ) i*((fderiv ℝ f (parameterCoordinates (t,ρ))) (pairAxis i)) := by
  change (fderiv ℝ (f ∘ parameterCoordinates) (t,ρ)) (pairAxis i)=_
  rw [fderiv_comp (t,ρ) hf (parameter_coordinates_contDiffAt 1 t ρ hρ).differentiableAt_one]
  simp only [ContinuousLinearMap.comp_apply,parameter_coordinates_fderiv_axis t ρ hρ i,map_smul,smul_eq_mul]

lemma rate_score_as_scaled_raw (t ρ : ℝ) (k : ℕ) (i : Fin 2) :
    rateScore t ρ k i=coordinateScale (t,ρ) i*logPartial (parameterCoordinates (t,ρ)) k i := by
  fin_cases i
  · change (-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k=
      (-Real.log 2*cutoff t)*(partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k)
    ring
  · change -partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k=
      (-1/ρ^2)*(partialShape (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k)
    ring


def indexDelta (i j : Fin 2) : ℝ := if i=j then 1 else 0

lemma index_delta_norm_le (i j : Fin 2) : ‖indexDelta i j‖ ≤ 1 := by
  by_cases h : i=j <;> simp [indexDelta,h]

def rateHessian (q : ℝ × ℝ) (k : ℕ) (i j : Fin 2) :=
  coordinateScale q i*coordinateScale q j*logSecond (parameterCoordinates q) k i j+
    indexDelta i j*coordinateScale2 q j*logPartial (parameterCoordinates q) k j

def rateThird (q : ℝ × ℝ) (k : ℕ) (l i j : Fin 2) :=
  coordinateScale q i*coordinateScale q j*coordinateScale q l*logThird (parameterCoordinates q) k l i j+
    indexDelta l i*coordinateScale2 q i*coordinateScale q j*logSecond (parameterCoordinates q) k i j+
    indexDelta l j*coordinateScale q i*coordinateScale2 q j*logSecond (parameterCoordinates q) k i j+
    indexDelta i j*indexDelta l j*coordinateScale3 q j*logPartial (parameterCoordinates q) k j+
    indexDelta i j*coordinateScale2 q j*coordinateScale q l*logSecond (parameterCoordinates q) k l j

lemma transformed_log_partial_contDiffAt (n : ℕ∞) (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (k : ℕ) (i : Fin 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => logPartial (parameterCoordinates q) k i) (t,ρ) := by
  exact (log_partial_contDiffAt n _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k i).comp
    (t,ρ) (parameter_coordinates_contDiffAt n t ρ hρ)

lemma transformed_log_second_contDiffAt (n : ℕ∞) (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (k : ℕ) (i j : Fin 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => logSecond (parameterCoordinates q) k i j) (t,ρ) := by
  exact (log_second_contDiffAt n _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k i j).comp
    (t,ρ) (parameter_coordinates_contDiffAt n t ρ hρ)

lemma transformed_log_partial_fderiv (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (k : ℕ) (i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => logPartial (parameterCoordinates q) k j) (t,ρ)) (pairAxis i)=
      coordinateScale (t,ρ) i*logSecond (parameterCoordinates (t,ρ)) k i j := by
  rw [parameter_comp_fderiv_axis _ t ρ hρ
    (log_partial_contDiffAt 1 _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k j).differentiableAt_one]
  rw [show parameterCoordinates (t,ρ)=(cutoff t,1/ρ) by rfl,
    log_partial_fderiv _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k i j]

lemma transformed_log_second_fderiv (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (k : ℕ) (i j l : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => logSecond (parameterCoordinates q) k j l) (t,ρ)) (pairAxis i)=
      coordinateScale (t,ρ) i*logThird (parameterCoordinates (t,ρ)) k i j l := by
  rw [parameter_comp_fderiv_axis _ t ρ hρ
    (log_second_contDiffAt 1 _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k j l).differentiableAt_one]
  rw [show parameterCoordinates (t,ρ)=(cutoff t,1/ρ) by rfl,
    log_second_fderiv _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k i j l]

lemma rate_score_fderiv (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (k : ℕ) (i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => rateScore q.1 q.2 k j) (t,ρ)) (pairAxis i)=rateHessian (t,ρ) k i j := by
  rw [show (fun q : ℝ × ℝ => rateScore q.1 q.2 k j)=
    (fun q : ℝ × ℝ => coordinateScale q j*logPartial (parameterCoordinates q) k j) from
      funext (fun q => rate_score_as_scaled_raw q.1 q.2 k j)]
  rw [product_fderiv_apply _ _ _ _ (coordinate_scale_contDiffAt 1 t ρ hρ j).1.differentiableAt_one
    (transformed_log_partial_contDiffAt 1 t ρ ht hρ k j).differentiableAt_one,
    coordinate_scale_fderiv t ρ hρ i j,transformed_log_partial_fderiv t ρ ht hρ k i j]
  unfold rateHessian indexDelta
  split_ifs <;> ring

lemma rate_hessian_contDiffAt (n : ℕ∞) (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (k : ℕ) (i j : Fin 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => rateHessian q k i j) (t,ρ) := by
  have si := (coordinate_scale_contDiffAt n t ρ hρ i).1
  have sj := (coordinate_scale_contDiffAt n t ρ hρ j).1
  have dj := (coordinate_scale_contDiffAt n t ρ hρ j).2.1
  have lij := transformed_log_second_contDiffAt n t ρ ht hρ k i j
  have lj := transformed_log_partial_contDiffAt n t ρ ht hρ k j
  unfold rateHessian
  fun_prop

lemma rate_hessian_fderiv (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (k : ℕ) (l i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => rateHessian q k i j) (t,ρ)) (pairAxis l)=rateThird (t,ρ) k l i j := by
  let q := (t,ρ)
  let v := pairAxis l
  have ds (r : Fin 2) : HasDerivAt (fun x : ℝ => coordinateScale (q+x • v) r)
      (indexDelta l r*coordinateScale2 q r) 0 := by
    have h := derivative_on_line (fun z : ℝ × ℝ => coordinateScale z r) q v
      (coordinate_scale_contDiffAt 1 t ρ hρ r).1.differentiableAt_one
    rw [coordinate_scale_fderiv t ρ hρ l r] at h
    simpa only [indexDelta,ite_mul,one_mul,zero_mul] using h
  have ds2 (r : Fin 2) : HasDerivAt (fun x : ℝ => coordinateScale2 (q+x • v) r)
      (indexDelta l r*coordinateScale3 q r) 0 := by
    have h := derivative_on_line (fun z : ℝ × ℝ => coordinateScale2 z r) q v
      (coordinate_scale_contDiffAt 1 t ρ hρ r).2.1.differentiableAt_one
    rw [coordinate_scale2_fderiv t ρ hρ l r] at h
    simpa only [indexDelta,ite_mul,one_mul,zero_mul] using h
  have dp (r : Fin 2) : HasDerivAt (fun x : ℝ => logPartial (parameterCoordinates (q+x • v)) k r)
      (coordinateScale q l*logSecond (parameterCoordinates q) k l r) 0 := by
    have h := derivative_on_line (fun z : ℝ × ℝ => logPartial (parameterCoordinates z) k r) q v
      (transformed_log_partial_contDiffAt 1 t ρ ht hρ k r).differentiableAt_one
    rw [transformed_log_partial_fderiv t ρ ht hρ k l r] at h
    exact h
  have dh : HasDerivAt (fun x : ℝ => logSecond (parameterCoordinates (q+x • v)) k i j)
      (coordinateScale q l*logThird (parameterCoordinates q) k l i j) 0 := by
    have h := derivative_on_line (fun z : ℝ × ℝ => logSecond (parameterCoordinates z) k i j) q v
      (transformed_log_second_contDiffAt 1 t ρ ht hρ k i j).differentiableAt_one
    rw [transformed_log_second_fderiv t ρ ht hρ k l i j] at h
    exact h
  have total := (((ds i).mul (ds j)).mul dh).add (((ds2 j).mul (dp j)).const_mul (indexDelta i j))
  have exactDerivative : HasDerivAt (fun x : ℝ => rateHessian (q+x • v) k i j) (rateThird q k l i j) 0 := by
    convert total using 1
    · funext x
      simp only [rateHessian,Pi.add_apply,Pi.mul_apply]
      ring
    · simp only [Pi.mul_apply,zero_smul,add_zero,rateThird]
      ring
  exact (derivative_on_line _ q v (rate_hessian_contDiffAt 1 t ρ ht hρ k i j).differentiableAt_one).unique exactDerivative

end YuleFit
