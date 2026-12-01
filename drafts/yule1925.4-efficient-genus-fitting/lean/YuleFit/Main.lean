module
public import YuleFit.Defs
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
  apply intervalIntegral.integral_pos_of_pos_on
  · apply ContinuousOn.mul
    · unfold weight; fun_prop (disch := intros; positivity)
    · fun_prop (disch := intros; positivity)
  · exact hb
  · exact fun u hu => positive u hu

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
  -- Set n=k+1 and h=θ(1-a)/a. For U ~ Beta(1,n),
  -- normalize the defining integral at its upper endpoint. Expand
  -- (1 + ((1-a)/a) U)^θ to second order, with a differentiated uniform
  -- O(U^3) Taylor remainder on compact interior neighborhoods. The log ratio
  -- has coefficients h, h²/2, and -h²+h³(1/3-1/θ) at orders 1/n..1/n³.
  -- Subtract the affine log-atom score; its residual is o(1). Its 1/n,
  -- 1/n² and 1/n³ coefficients therefore vanish successively.
  sorry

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
    field_simp [ht.ne',hρ.ne',det] <;> ring


theorem mass_and_moments (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∑' k, prob a θ k)=1 ∧ prob a θ 0=singleton a θ ∧
    (∑' k, (k+1:ℝ)*prob a θ k)=meanSize a θ := by
  -- Sum the geometric law conditional on u. Integrate u and 1/u against
  -- the cutoff mixing law; at θ=1 its integral is logarithmic.
  sorry

theorem score_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun z => prob z θ k) (partialA a θ k) a ∧
    HasDerivAt (fun z => prob a z k) (partialShape a θ k) θ := by
  -- The moving lower boundary cancels the θ portion of the atom derivative.
  -- For the shape derivative the domain is compact and bounded away from zero.
  sorry

theorem moment_range (f M : ℝ) (hf : 0<f) (hf1 : f<1) :
    ((∃ p : ℝ × ℝ, isMoment f M p) ↔
      1/f<M ∧ (f/(1-f)≤1 ∨ M<(f/(1-f))/(f/(1-f)-1))) ∧
    Set.Subsingleton {p | isMoment f M p} := by
  -- On singleton=f solve a=[f-(1-f)θ]^(1/(1+θ)); the derivative of the
  -- mean along the curve is meanJac/a^θ>0. Evaluate its two endpoint limits.
  sorry

theorem residual_summable (a θ x y o b c : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    Summable (fun k => prob a θ k * (fc a θ o b c x y k)^2) := by
  -- Upper-bound p by (1-a)^k and bound both log derivatives by C*(1+k)
  -- using the positive atom, respectively the bounded shape multiplier.
  sorry

theorem information_strict_model (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (o b c : ℝ) :
    0 < ∑' k, prob a θ k * (fc a θ o b c x y k)^2 := by
  exact information_strict a θ x y ha hb hθ v o b c (residual_summable a θ x y o b c ha hb hθ)

theorem strict_information_order (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    (information t ρ -
      (response t ρ).transpose * (summaryCov t ρ)⁻¹ * response t ρ).PosDef := by
  -- Apply information_strict_model to the least-squares coefficients and use
  -- the nonsingular diagonal differential from time and rate ratio to a, θ.
  sorry

theorem strict_covariance (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    (oldCov t ρ - (information t ρ)⁻¹).PosDef := by
  -- The score's projection onto centered summaries has covariance Jᵀ Σ⁻¹ J.
  -- Full support and the model residual theorem give strict positivity of its
  -- complement. Invert the two positive matrices, using the Jacobian's rank.
  sorry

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
  -- Root-n consistency of the moment inverse and the score Taylor expansion.
  sorry

theorem efficient_one_step (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    Filter.Tendsto (fun n : ℕ =>
      ∑' w : Fin n → ℕ, (likelihood t ρ w : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt n *
          (v 0 * ((estimate w).1-t) + v 1 * ((estimate w).2-ρ))) : ℂ)))
      Filter.atTop (nhds (limitChar t ρ v : ℂ)) := by
  -- The positive moment Jacobian gives a root-n consistent start. Taylor
  -- expand the average score there, use the geometric envelope for uniform
  -- LLN locally, and apply the iid CLT to I⁻¹ times the score sum.
  sorry

end YuleFit
