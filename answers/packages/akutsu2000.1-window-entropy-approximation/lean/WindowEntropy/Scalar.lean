module
public import WindowEntropy.Defs

/-! Scalar bounds for the relative entropy remainder. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Set Real

theorem rise {a b : ℝ} (ab : a ≤ b) (f : ℝ → ℝ) (hc : ContinuousOn f (Icc a b))
    (h : ∀ x, a < x → x < b → ∃ v : ℝ, HasDerivAt f v x ∧ 0 ≤ v) : f a ≤ f b := by
  have hh : ∀ x ∈ interior (Icc a b), ∃ v, HasDerivAt f v x ∧ 0 ≤ v := by
    rw [interior_Icc]
    exact fun x hx => h x hx.1 hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc _ _ (left_mem_Icc.mpr ab)
    (right_mem_Icc.mpr ab) ab
  · intro x hx
    obtain ⟨v,hv,_⟩ := hh x hx
    exact hv.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨v,hv,ht⟩ := hh x hx
  rw [hv.deriv]
  exact ht

theorem phi_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt phi (log x) x := by
  have d := (((hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1)
  rw [add_sub_cancel_right] at d
  exact d

theorem phi_cont : Continuous phi :=
  (Real.continuous_mul_log.sub continuous_id').add continuous_const

theorem phi_diff (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    (x-1)^2/2-phi x ≤ (y-1)^2/2-phi y := by
  refine rise h (fun z => (z-1)^2/2-phi z)
    ((by have := phi_cont; fun_prop : Continuous _).continuousOn) ?_
  intro z h1 _
  have hp := hx.trans_lt h1
  refine ⟨_,((((hasDerivAt_id' z).sub_const 1).pow 2).div_const 2).sub (phi_deriv hp),?_⟩
  simp
  linarith [log_le_sub_one_of_pos hp]

theorem log_mid {z : ℝ} (hz : 1 ≤ z) : 2*(z-1) ≤ (z+1)*log z := by
  let f (x : ℝ) := (x+1)*log x - 2*(x-1)
  have h : f 1 ≤ f z := by
    have hc : ContinuousOn f (Icc 1 z) := by
      apply ContinuousOn.sub
      · exact (continuousOn_id.add continuousOn_const).mul
          (continuousOn_id.log (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))
      fun_prop
    refine rise hz f hc ?_
    intro x h _
    have hp : 0 < x := by linarith
    refine ⟨_,(((hasDerivAt_id' x).add_const 1).mul (Real.hasDerivAt_log hp.ne')).sub
      (((hasDerivAt_id' x).sub_const 1).const_mul 2),?_⟩
    have u := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at u
    simp only [add_mul,one_mul,mul_inv_cancel₀ hp.ne']
    linarith
  simp [f] at h
  linarith

theorem gamma_antitone {z B : ℝ} (hz : 1 < z) (upper : z ≤ B) : gamma B ≤ gamma z := by
  have hc : ContinuousOn gamma (Icc z B) := by
    apply phi_cont.continuousOn.div (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hz.trans_le hx.1).ne')
  apply neg_le_neg_iff.mp
  refine rise upper (fun t => -gamma t) hc.neg ?_
  intro t ht _
  have hp := hz.trans ht
  have hs := sub_pos.mpr hp
  have hd := (phi_deriv (show 0 < t by linarith)).div (((hasDerivAt_id' t).sub_const 1).pow 2)
    (pow_ne_zero 2 hs.ne')
  refine ⟨_,hd.neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))⟩
  simp only [phi,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  nlinarith [mul_le_mul_of_nonneg_left (log_mid hp.le) hs.le]

theorem scalar_bounds (B z : ℝ) (hB : 1<B) (hz : 0≤z) (upper : z≤B) :
    gamma B*(z-1)^2≤phi z ∧ phi z≤(z-1)^2 := by
  constructor
  · rcases le_or_gt z 1 with h|h
    · have one : phi 1 = 0 := by simp [phi]
      have g : gamma B ≤ 1/2 := by
        rw [gamma,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hB))]
        linarith [phi_diff 1 B zero_le_one hB.le]
      linarith [mul_le_mul_of_nonneg_right g (sq_nonneg (z-1)),phi_diff z 1 hz h]
    have e := gamma_antitone h upper
    change gamma B ≤ phi z / (z-1)^2 at e
    rwa [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h))] at e
  rcases hz.eq_or_lt with rfl|h
  · norm_num [phi]
  unfold phi
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) h.le]
end WindowEntropy
