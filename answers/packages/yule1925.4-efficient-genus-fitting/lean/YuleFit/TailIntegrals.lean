module
public import YuleFit.BetaMoments
public import YuleFit.TaylorBounds
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval

lemma quadratic_integral (A B D : ℝ) (k : ℕ) :
    (∫ z : ℝ in 0..1,(A+B*z+D*z^2/2)*(1-z)^k) =
      A/(k+1:ℝ)+B/((k+1:ℝ)*(k+2:ℝ))+D/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)) := by
  have eq : (fun z : ℝ => (A+B*z+D*z^2/2)*(1-z)^k) =
      fun z => A*(1-z)^k+B*(z*(1-z)^k)+(D/2)*(z^2*(1-z)^k) := by
    funext z
    ring
  have one : IntervalIntegrable (fun z : ℝ => z*(1-z)^k) MeasureTheory.volume 0 1 :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable 0 1
  have two : IntervalIntegrable (fun z : ℝ => z^2*(1-z)^k) MeasureTheory.volume 0 1 :=
    ((continuous_id.pow 2).mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable 0 1
  rw [eq,intervalIntegral.integral_add
      (((beta_kernel_integrable k).const_mul A).add (one.const_mul B)) (two.const_mul (D/2)),
    intervalIntegral.integral_add ((beta_kernel_integrable k).const_mul A) (one.const_mul B),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    beta_zero,beta_one,beta_two]
  ring

lemma integrated_cubic_bound (f : ℝ → ℝ) (A B D C : ℝ)
    (hf : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (remainder : ∀ z ∈ Set.Icc (0:ℝ) 1, ‖f z-(A+B*z+D*z^2/2)‖≤C*z^3) (k : ℕ) :
    ‖(∫ z : ℝ in 0..1,f z*(1-z)^k)-
      (A/(k+1:ℝ)+B/((k+1:ℝ)*(k+2:ℝ))+D/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)))‖ ≤
      C*6/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)) := by
  let P := fun z : ℝ => A+B*z+D*z^2/2
  have pc : Continuous P := by dsimp [P]; fun_prop
  have kernel : Continuous (fun z : ℝ => (1-z)^k) := (continuous_const.sub continuous_id).pow k
  have fInt : IntervalIntegrable (fun z : ℝ => f z*(1-z)^k) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one,Pi.mul_def] using hf.mul kernel.continuousOn
  have pInt : IntervalIntegrable (fun z : ℝ => P z*(1-z)^k) MeasureTheory.volume 0 1 := by
    simpa only [Pi.mul_def] using (pc.mul kernel).intervalIntegrable 0 1
  have eq : (∫ z : ℝ in 0..1,f z*(1-z)^k)-
      (A/(k+1:ℝ)+B/((k+1:ℝ)*(k+2:ℝ))+D/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ))) =
      ∫ z : ℝ in 0..1,(f z-P z)*(1-z)^k := by
    rw [← quadratic_integral A B D k,← intervalIntegral.integral_sub fInt pInt]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [P]
    ring
  have normInt : IntervalIntegrable (fun z : ℝ => ‖(f z-P z)*(1-z)^k‖) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one,Pi.mul_def,Pi.sub_def] using ((hf.sub pc.continuousOn).mul kernel.continuousOn).norm
  have cInt : IntervalIntegrable (fun z : ℝ => C*z^3*(1-z)^k) MeasureTheory.volume 0 1 :=
    ((continuous_const.mul (continuous_id.pow 3)).mul kernel).intervalIntegrable 0 1
  rw [eq]
  calc ‖∫ z : ℝ in 0..1,(f z-P z)*(1-z)^k‖ ≤
           ∫ z : ℝ in 0..1,‖(f z-P z)*(1-z)^k‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
       _ ≤ ∫ z : ℝ in 0..1,C*z^3*(1-z)^k := by
         apply intervalIntegral.integral_mono_on zero_le_one normInt cInt
         intro z hz
         rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) k)]
         exact mul_le_mul_of_nonneg_right (remainder z hz) (pow_nonneg (sub_nonneg.mpr hz.2) k)
       _ = C*6/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)) := by
         rw [show (fun z : ℝ => C*z^3*(1-z)^k) = (fun z => C*(z^3*(1-z)^k)) by funext z; ring,
           intervalIntegral.integral_const_mul,beta_three]
         ring

/-- The manuscript's beta-integral expansion, including a uniform fourth-order remainder. -/
lemma integrated_taylor_expansion (f : ℝ → ℝ)
    (hf : ∀ z ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 3 f z) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ,
      ‖(∫ z : ℝ in 0..1,f z*(1-z)^k)-
        (f 0/(k+1:ℝ)+deriv f 0/((k+1:ℝ)*(k+2:ℝ))+
          deriv (deriv f) 0/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)))‖ ≤
        C*6/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)) := by
  obtain ⟨C,hC,bound⟩ := cubic_taylor_of_contDiffAt f hf
  refine ⟨C,hC,fun k => ?_⟩
  exact integrated_cubic_bound f _ _ _ C (fun z hz => (hf z hz).continuousAt.continuousWithinAt) bound k

end YuleFit
