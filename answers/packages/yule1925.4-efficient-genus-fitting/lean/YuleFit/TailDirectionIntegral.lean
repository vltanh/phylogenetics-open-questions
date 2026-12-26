module
public import YuleFit.TailScore
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval

lemma power_kernel_continuous (c θ : ℝ) (hc : 0<c) :
    ContinuousOn (tailPower c θ) (Set.Icc (0:ℝ) 1) := by
  intro z hz
  have positive : 0<1+c*z := by nlinarith [mul_nonneg hc.le hz.1]
  exact (tail_power_gradient c θ z positive).continuousAt.continuousWithinAt

lemma direction_integral (c θ dc y : ℝ) (hc : 0<c) (k : ℕ) :
    (∫ z : ℝ in 0..1,tailDirection c θ dc y z*(1-z)^k) =
      (θ*dc+c*y)*tailIntegral c θ k + (θ*c)*dc*(∫ z : ℝ in 0..1,θ*z*(1+c*z)^(θ-1)*(1-z)^k)+
        (θ*c)*y*(∫ z : ℝ in 0..1,(1+c*z)^θ*Real.log (1+c*z)*(1-z)^k) := by
  have p := power_kernel_continuous c θ hc
  have q := power_kernel_continuous c (θ-1) hc
  have logs : ContinuousOn (fun z : ℝ => Real.log (1+c*z)) (Set.Icc (0:ℝ) 1) := by
    apply continuousOn_of_forall_continuousAt
    intro z hz
    have positive : 0<1+c*z := by nlinarith [mul_nonneg hc.le hz.1]
    exact (by fun_prop : ContinuousAt (fun z : ℝ => 1+c*z) z).log positive.ne'
  have geom : Continuous (fun z : ℝ => (1-z)^k) := (continuous_const.sub continuous_id).pow k
  have i₀ : IntervalIntegrable (fun z : ℝ => (1+c*z)^θ*(1-z)^k) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one,Pi.mul_def,tailPower,id_eq] using p.mul geom.continuousOn
  have i₁ : IntervalIntegrable (fun z : ℝ => θ*z*(1+c*z)^(θ-1)*(1-z)^k) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one,Pi.mul_def,tailPower,id_eq] using
      ((continuousOn_const.mul continuousOn_id).mul q).mul geom.continuousOn
  have i₂ : IntervalIntegrable (fun z : ℝ => (1+c*z)^θ*Real.log (1+c*z)*(1-z)^k) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one,Pi.mul_def,tailPower,id_eq] using (p.mul logs).mul geom.continuousOn
  have eq : (fun z : ℝ => tailDirection c θ dc y z*(1-z)^k) = fun z =>
      (θ*dc+c*y)*((1+c*z)^θ*(1-z)^k) +
      ((θ*c)*dc)*(θ*z*(1+c*z)^(θ-1)*(1-z)^k) +
      ((θ*c)*y)*((1+c*z)^θ*Real.log (1+c*z)*(1-z)^k) := by
    funext z
    unfold tailDirection tailPower
    ring
  rw [eq,intervalIntegral.integral_add
    ((i₀.const_mul (θ*dc+c*y)).add (i₁.const_mul ((θ*c)*dc))) (i₂.const_mul ((θ*c)*y)),
    intervalIntegral.integral_add (i₀.const_mul (θ*dc+c*y)) (i₁.const_mul ((θ*c)*dc)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

lemma correction_direction_integral (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    x*correctionCutoff a θ k+y*correctionShape a θ k =
      ∫ z : ℝ in 0..1,tailDirection (tailRatio a) θ (-x/a^2) y z*(1-z)^k := by
  rw [direction_integral _ _ _ _ (tail_ratio_positive a ha hb)]
  have h : θ*tailRatio a=H a θ := by unfold tailRatio H; ring
  rw [h]
  unfold correctionCutoff correctionShape
  ring

end YuleFit
