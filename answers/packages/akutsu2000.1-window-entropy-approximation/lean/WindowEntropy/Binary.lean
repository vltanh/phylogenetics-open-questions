module
public import WindowEntropy.Scalar

/-! Quadratic bounds for uniform binary divergence. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Real Set

theorem contH : Continuous H :=
  (((continuous_const.add continuous_id').mul_log).add
    ((continuous_const.sub continuous_id').mul_log)).div_const 2

theorem dH {x : ℝ} (h : 0 ≤ x) (h' : x < 1) : HasDerivAt H (slopeH x) x := by
  have a := (hasDerivAt_mul_log (show 1+x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_add 1)
  have b := (hasDerivAt_mul_log (show 1-x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  have c := (a.add b).div_const 2
  convert c using 1
  · rfl
  unfold slopeH
  ring

theorem dSlope {x : ℝ} (h : 0 ≤ x) (h' : x < 1) :
    HasDerivAt slopeH (1/(1-x^2)) x := by
  have p : 0 < 1+x := by linarith
  have m : 0 < 1-x := by linarith
  have d : 0 < 1-x^2 := by nlinarith
  have a := ((hasDerivAt_id' x).const_add 1).log p.ne'
  have b := ((hasDerivAt_id' x).const_sub 1).log m.ne'
  have c := (a.sub b).div_const 2
  convert c using 1
  · rfl
  field_simp
  ring

theorem cSlope {x : ℝ} (h' : x < 1) : ContinuousOn slopeH (Icc 0 x) := by
  intro y hy
  exact (dSlope hy.1 (hy.2.trans_lt h')).continuousAt.continuousWithinAt

theorem slope_low {x : ℝ} (h : 0 ≤ x) (h' : x < 1) : x ≤ slopeH x := by
  have aux : slopeH 0 - 0 ≤ slopeH x - x := by
    refine rise h (fun t => slopeH t - t) ((cSlope h').sub continuousOn_id) ?_
    intro y hy hy'
    refine ⟨_,(dSlope hy.le (hy'.trans h')).sub (hasDerivAt_id' y),?_⟩
    rw [sub_nonneg,le_div_iff₀ (by nlinarith : 0 < 1-y^2)]
    nlinarith
  have z : slopeH 0 = 0 := by simp [slopeH]
  linarith

theorem slope_high {x : ℝ} (h : 0 ≤ x) (h' : x < 1) : slopeH x ≤ x/(1-x^2) := by
  have num : ∀ y ∈ Icc (0:ℝ) x, 0 < 1-y^2 := by
    rintro y ⟨u,v⟩; nlinarith
  let f (t : ℝ) := t/(1-t^2) - slopeH t
  have aux : f 0 ≤ f x := by
    have hc : ContinuousOn f (Icc 0 x) := (continuousOn_id.div (by fun_prop)
      (fun y hy => (num _ hy).ne')).sub (cSlope h')
    refine rise h f hc ?_
    intro y hy hy'
    have p := num y ⟨hy.le,hy'.le⟩
    have hd := (hasDerivAt_id' y).div (((hasDerivAt_id' y).pow 2).const_sub 1) p.ne'
    refine ⟨_,hd.sub (dSlope hy.le (hy'.trans h')),?_⟩
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp
    nlinarith
  have z : f 0 = 0 := by simp [f,slopeH]
  rw [z] at aux
  exact sub_nonneg.mp aux

theorem H_slope {x : ℝ} (h : 0 ≤ x) (h' : x < 1) : 2*H x ≤ x*slopeH x := by
  have aux := rise h (fun y => y*slopeH y-2*H y)
    ((continuousOn_id.mul (cSlope h')).sub (continuousOn_const.mul contH.continuousOn))
    (by
      intro y hy hy'
      have m := hy'.trans h'
      refine ⟨_,((hasDerivAt_id' y).mul (dSlope hy.le m)).sub
        ((dH hy.le m).const_mul 2),?_⟩
      have u := slope_high hy.le m
      rw [one_mul,←mul_div_assoc,mul_one]
      linarith)
  have z : H 0 = 0 := by simp [H]
  simp only [zero_mul,z,mul_zero,sub_zero] at aux
  linarith

theorem H_bounds (u : ℝ) (h : 0 ≤ u) (h' : u ≤ 1) : u^2/2 ≤ H u ∧ H u ≤ log 2*u^2 := by
  have z : H 0 = 0 := by simp [H]
  constructor
  · have aux := rise h (fun t => H t-t^2/2)
      (contH.continuousOn.sub (by fun_prop))
      (by
        intro y hy hy'
        have m := hy'.trans_le h'
        refine ⟨_,(dH hy.le m).sub (((hasDerivAt_id' y).pow 2).div_const 2),?_⟩
        simp
        linarith [slope_low hy.le m])
    linarith
  rcases h.eq_or_lt with rfl|hp
  · simp [z]
  have aux := rise h' (fun t => H t/t^2)
    (contH.continuousOn.div (show ContinuousOn (fun y : ℝ => y^2) (Icc u 1) by fun_prop)
      (fun y hy => pow_ne_zero 2 (hp.trans_le hy.1).ne'))
    (by
      intro y hy hy'
      have m := hp.trans hy
      have hd := (dH m.le hy').div ((hasDerivAt_id' y).pow 2) (pow_ne_zero 2 m.ne')
      refine ⟨_,hd,div_nonneg ?_ (sq_nonneg _)⟩
      simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
      nlinarith [mul_le_mul_of_nonneg_left (H_slope m.le hy') m.le])
  have e : H 1 = log 2 := by norm_num [H]
  rw [e,one_pow,div_one,div_le_iff₀ (sq_pos_of_pos hp)] at aux
  exact aux

theorem binary_bounds (u : ℝ) (hu : |u|≤1) :
    u^2/2 ≤ ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ∧
    ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ≤ Real.log 2*u^2 := by
  have aux := H_bounds |u| (abs_nonneg u) hu
  have e : H |u| = H u := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    simp [H,sub_eq_add_neg,add_comm]
  rw [e,sq_abs] at aux
  exact aux
end WindowEntropy
