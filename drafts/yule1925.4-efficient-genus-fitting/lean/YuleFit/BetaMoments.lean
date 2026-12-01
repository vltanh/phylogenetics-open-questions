module
public import YuleFit.Defs
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval

lemma beta_zero (k : ℕ) : (∫ z : ℝ in 0..1,(1-z)^k)=1/(k+1:ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^k) 1]
  simp [integral_pow]

lemma beta_kernel_integrable (k : ℕ) :
    IntervalIntegrable (fun z : ℝ => (1-z)^k) MeasureTheory.volume 0 1 :=
  ((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1

lemma beta_one (k : ℕ) : (∫ z : ℝ in 0..1,z*(1-z)^k)=1/((k+1:ℝ)*(k+2:ℝ)) := by
  have eq : (∫ z : ℝ in 0..1,z*(1-z)^k) =
      (∫ z : ℝ in 0..1,(1-z)^k)-(∫ z : ℝ in 0..1,(1-z)^(k+1)) := by
    rw [← intervalIntegral.integral_sub (beta_kernel_integrable k) (beta_kernel_integrable (k+1))]
    apply intervalIntegral.integral_congr
    intro z _
    change z*(1-z)^k = (1-z)^k-(1-z)^(k+1)
    rw [pow_succ]
    ring
  rw [eq,beta_zero,beta_zero]
  push_cast
  field_simp
  ring

lemma beta_two (k : ℕ) : (∫ z : ℝ in 0..1,z^2*(1-z)^k)=
    2/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)) := by
  have eq : (∫ z : ℝ in 0..1,z^2*(1-z)^k) =
      ((∫ z : ℝ in 0..1,(1-z)^k)-2*(∫ z : ℝ in 0..1,(1-z)^(k+1)))+
        (∫ z : ℝ in 0..1,(1-z)^(k+2)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (beta_kernel_integrable k) ((beta_kernel_integrable (k+1)).const_mul 2),
      ← intervalIntegral.integral_add
        ((beta_kernel_integrable k).sub ((beta_kernel_integrable (k+1)).const_mul 2))
        (beta_kernel_integrable (k+2))]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [pow_add,pow_one,pow_two]
    ring
  rw [eq,beta_zero,beta_zero,beta_zero]
  push_cast
  field_simp
  ring

lemma beta_three (k : ℕ) : (∫ z : ℝ in 0..1,z^3*(1-z)^k)=
    6/((k+1:ℝ)*(k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)) := by
  have eq : (∫ z : ℝ in 0..1,z^3*(1-z)^k) =
      (((∫ z : ℝ in 0..1,(1-z)^k)-3*(∫ z : ℝ in 0..1,(1-z)^(k+1)))+
        3*(∫ z : ℝ in 0..1,(1-z)^(k+2)))-(∫ z : ℝ in 0..1,(1-z)^(k+3)) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (beta_kernel_integrable k) ((beta_kernel_integrable (k+1)).const_mul 3),
      ← intervalIntegral.integral_add
        ((beta_kernel_integrable k).sub ((beta_kernel_integrable (k+1)).const_mul 3))
        ((beta_kernel_integrable (k+2)).const_mul 3),
      ← intervalIntegral.integral_sub
        (((beta_kernel_integrable k).sub ((beta_kernel_integrable (k+1)).const_mul 3)).add
          ((beta_kernel_integrable (k+2)).const_mul 3)) (beta_kernel_integrable (k+3))]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [pow_add,pow_one]
    ring
  rw [eq,beta_zero,beta_zero,beta_zero,beta_zero]
  push_cast
  field_simp
  ring

end YuleFit
