module
public import YuleFit.Defs
public import YuleFit.Moments
public import YuleFit.Derivatives
public import YuleFit.ScoreEnvelopes
public import YuleFit.TailScoreLimits
public import YuleFit.ProjectionGram
public import YuleFit.ResponseJacobian
public import YuleFit.CovarianceOrder
public import YuleFit.MomentRange
public import YuleFit.LinearCLT
public import YuleFit.CharacteristicTransfer
public import YuleFit.ActualExpansion
public noncomputable section
namespace YuleFit
open scoped BigOperators Interval Topology

theorem prob_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    0 < prob a θ k := by
  unfold prob
  apply add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos ha _) (pow_pos (sub_pos.mpr hb) _))
  apply mul_nonneg hθ.le
  apply intervalIntegral.integral_nonneg hb.le
  intro u hu
  exact mul_nonneg (Real.rpow_nonneg (ha.le.trans hu.1) _) (pow_nonneg (sub_nonneg.mpr hu.2) _)

theorem jac_algebra (a θ J1 J2 : ℝ) (ha : 0<a) :
    a^θ*(-J2)-J1*(-(a^θ)/a^2) = a^θ*(J1/a^2-J2) := by ring

theorem jac_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) :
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

theorem rank_from_tail (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (h1 : dH a θ x y=0) (h3 : dC3 a θ x y=0) : x=0 ∧ y=0 := by
  have hH : H a θ ≠ 0 := (div_pos (mul_pos hθ (sub_pos.mpr hb)) ha).ne'
  have hc : (H a θ)^3*y/θ^2=0 := by simpa [dC3,h1] using h3
  have hp := (div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero _ hθ.ne')
  have hy := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hH)
  refine ⟨?_,hy⟩
  unfold dH at h1; rw [hy] at h1
  have : θ*x=0 := by field_simp [ha.ne'] at h1; linarith
  exact (mul_eq_zero.mp this).resolve_left hθ.ne'

/-- Directions that are affine in genus size beyond singletons must annihilate
the 1/k and 1/k^3 log-probability coefficients. -/
theorem affine_forces_coefficients (a θ x y c d : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (hh : ∀ k : ℕ, 1 ≤ k → dirScore a θ x y k = c+d*(k+1:ℝ)) :
    dH a θ x y=0 ∧ dC3 a θ x y=0 := by
  exact affine_forces_coefficients_core a θ x y c d ha hb hθ hh

theorem score_not_affine (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (c d : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ dirScore a θ x y k ≠ c+d*(k+1:ℝ) := by
  by_contra! h
  obtain ⟨h1,h3⟩ := affine_forces_coefficients a θ x y c d ha hb hθ h
  obtain ⟨hx,hy⟩ := rank_from_tail a θ x y ha hb hθ h1 h3
  exact v.elim (fun hn => hn hx) (fun hn => hn hy)

theorem information_strict (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (o b c : ℝ)
    (finiteMoment : Summable (fun k => prob a θ k * (fc a θ o b c x y k)^2)) :
    0 < ∑' k, prob a θ k * (fc a θ o b c x y k)^2 := by
  obtain ⟨j,hj,ne⟩ := score_not_affine a θ x y ha hb hθ v o b
  have hfc : fc a θ o b c x y j ≠ 0 := by
    simp only [fc, if_neg (by omega : j≠0), add_zero, sub_ne_zero]
    exact ne
  have hp := mul_pos (prob_positive a θ ha hb hθ j) (sq_pos_of_ne_zero hfc)
  exact hp.trans_le (finiteMoment.le_tsum j fun k _ =>
    mul_nonneg (prob_positive a θ ha hb hθ k).le (sq_nonneg _))

theorem one_step_both_coordinates (t ρ A B D s h : ℝ) (ht : 0<t) (hρ : 0<ρ)
    (det : A*D-B^2 ≠ 0) :
    let est := oneStep t ρ A B D s h
    0 < est.1 ∧ 0 < est.2 ∧
    A*(t*Real.log (est.1/t)) + B*(ρ*Real.log (est.2/ρ)) = s ∧
    B*(t*Real.log (est.1/t)) + D*(ρ*Real.log (est.2/ρ)) = h := by
  dsimp [oneStep]
  refine ⟨mul_pos ht (Real.exp_pos _),mul_pos hρ (Real.exp_pos _),?_,?_⟩ <;>
    simp only [mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ hρ.ne', Real.log_exp] <;>
    ring_nf at det ⊢ <;> field_simp [ht.ne',hρ.ne',det] <;> ring


theorem mass_and_moments (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∑' k, prob a θ k)=1 ∧ prob a θ 0=singleton a θ ∧
    (∑' k : ℕ, (k+1:ℝ)*prob a θ k)=meanSize a θ := by
  exact mass_and_moments_core a θ ha hb hθ

theorem score_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun z => prob z θ k) (partialA a θ k) a ∧
    HasDerivAt (fun z => prob a z k) (partialShape a θ k) θ := by
  exact score_gradient_core a θ ha hb hθ k

theorem moment_range (f M : ℝ) (hf : 0<f) (hf1 : f<1) :
    ((∃ p : ℝ × ℝ, isMoment f M p) ↔
      1/f<M ∧ (f/(1-f)≤1 ∨ M<(f/(1-f))/(f/(1-f)-1))) ∧
    Set.Subsingleton {p | isMoment f M p} := by
  exact moment_range_core f M hf hf1

theorem residual_summable (a θ x y o b c : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    Summable (fun k => prob a θ k * (fc a θ o b c x y k)^2) := by
  exact residual_summable_core a θ x y o b c ha hb hθ

theorem information_strict_model (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (o b c : ℝ) :
    0 < ∑' k, prob a θ k * (fc a θ o b c x y k)^2 := by
  exact information_strict a θ x y ha hb hθ v o b c (residual_summable a θ x y o b c ha hb hθ)

theorem strict_information_order (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    (information t ρ -
      (response t ρ).transpose * (summaryCov t ρ)⁻¹ * response t ρ).PosDef := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  have hg := rate_score_growth t ρ ht hρ
  have hh := centered_summary_growth t ρ
  have hSigma : (modelGram (cutoff t) (1/ρ) (centeredSummary t ρ)).PosDef := by
    rw [← summary_covariance_gram]
    exact summary_covariance_posDef t ρ ht hρ
  rw [information_gram,response_cross,summary_covariance_gram,
    ← projection_residual_gram _ _ ha hb hθ _ _ hg hh hSigma]
  apply model_gram_posDef _ _ ha hb hθ _ (row_subtract_growth _ _ hg (row_map_growth _ _ hh))
  intro v hv
  let L := (modelCross (cutoff t) (1/ρ) (centeredSummary t ρ) (rateScore t ρ)).transpose*
    (modelGram (cutoff t) (1/ρ) (centeredSummary t ρ))⁻¹
  have positive := information_strict_model (cutoff t) (1/ρ)
    ((-Real.log 2*cutoff t)*v 0) ((-1/ρ^2)*v 1) ha hb hθ
    (rate_direction_nonzero t ρ ht hρ v hv)
    (-(v 0*L 0 0+v 1*L 1 0)*means t ρ 0-(v 0*L 0 1+v 1*L 1 1)*means t ρ 1)
    (v 0*L 0 1+v 1*L 1 1) (v 0*L 0 0+v 1*L 1 0)
  change 0 < modelInner (cutoff t) (1/ρ)
    (rowLinear (rowSubtract (rateScore t ρ) (rowMap L (centeredSummary t ρ))) v)
    (rowLinear (rowSubtract (rateScore t ρ) (rowMap L (centeredSummary t ρ))) v)
  unfold modelInner
  simp_rw [rate_residual_as_fc]
  simpa only [pow_two,mul_assoc] using positive

theorem strict_covariance (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    (oldCov t ρ - (information t ρ)⁻¹).PosDef := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hJ : IsUnit (response t ρ) := by
    rw [response_jacobian t ρ ht hρ]
    apply IsUnit.mul
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [moment_jacobian_det _ _ ha hb]
      exact isUnit_iff_ne_zero.mpr (jac_positive _ _ ha hb).ne'
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [Matrix.det_diagonal,Fin.prod_univ_two]
      change IsUnit ((-Real.log 2*cutoff t)*(-1/ρ^2))
      apply isUnit_iff_ne_zero.mpr
      exact mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)).ne') ha.ne')
        (div_ne_zero (by norm_num) (pow_ne_zero 2 hρ.ne'))
  exact covariance_strict_of_projection (information t ρ) (summaryCov t ρ) (response t ρ)
    (summary_covariance_posDef t ρ ht hρ) hJ (strict_information_order t ρ ht hρ)

theorem estimate_positive {n : ℕ} (w : Fin n → ℕ) :
    0<(estimate w).1 ∧ 0<(estimate w).2 := by
  have hs : 0<(start w).1 ∧ 0<(start w).2 := by
    classical
    unfold start
    split
    next h => exact ⟨(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩
    next => norm_num
  dsimp [estimate,oneStep]
  exact ⟨mul_pos hs.1 (Real.exp_pos _),mul_pos hs.2 (Real.exp_pos _)⟩

theorem linear_expansion (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) (ε : ℝ) (hε : 0<ε) :
    Filter.Tendsto (fun n : ℕ => ∑' w : Fin n → ℕ,
      if ε < |contrastError t ρ v w - linearScore t ρ v w| then likelihood t ρ w else 0)
      Filter.atTop (nhds 0) := by
  exact original_linear_expansion t ρ ht hρ v ε hε

theorem efficient_one_step (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    Filter.Tendsto (fun n : ℕ =>
      ∑' w : Fin n → ℕ, (likelihood t ρ w : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt n *
          (v 0 * ((estimate w).1-t) + v 1 * ((estimate w).2-ρ))) : ℂ)))
      Filter.atTop (nhds (limitChar t ρ v : ℂ)) := by
  have error (δ : ℝ) (hδ : 0<δ) :
      Filter.Tendsto (fun n : ℕ => (sampleLaw t ρ ht hρ n).real
        {w | δ < |contrastError t ρ v w-linearScore t ρ v w|}) Filter.atTop (nhds 0) := by
    have representation (n : ℕ) : (sampleLaw t ρ ht hρ n).real
        {w | δ < |contrastError t ρ v w-linearScore t ρ v w|}=
        ∑' w : Fin n → ℕ,if δ < |contrastError t ρ v w-linearScore t ρ v w| then likelihood t ρ w else 0 := by
      rw [sample_event_probability]
      apply tsum_congr
      intro w
      simp only [Set.indicator_apply,Set.mem_setOf_eq]
    simp_rw [representation]
    exact linear_expansion t ρ ht hρ v δ hδ
  have linear := linear_score_characteristic_limit t ρ ht hρ v
  simp_rw [← sample_characteristic_function t ρ ht hρ] at linear
  have limit := sample_characteristic_transfer t ρ ht hρ
    (fun _ => contrastError t ρ v) (fun _ => linearScore t ρ v) (limitChar t ρ v) error linear
  simp_rw [sample_characteristic_function t ρ ht hρ] at limit
  simpa only [contrastError,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub] using limit

end YuleFit
