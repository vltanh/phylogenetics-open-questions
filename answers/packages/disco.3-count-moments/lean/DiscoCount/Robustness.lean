module
public import DiscoCount.Defs

@[expose] public noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace DiscoCount
variable {Ω V L : Type*} [MeasurableSpace Ω]

theorem clock_error (rate H L ε : ℝ)
    (hl : 0 ≤ rate) (hu : rate ≤ 1/10000000) (hh : 0 ≤ H)
    (hh' : H ≤ 2) (hL : L ≤ 8) (he : ε ≤ 1/10000000) :
    6 * (Real.exp (rate*H) - Real.exp (-rate*L) + 8*ε) ≤ 12/1000000 := by
  have hv : rate*H ≤ 1/2 := by nlinarith
  have hx : Real.exp (rate*H) ≤ 1+2*(rate*H) := by
    refine (Real.exp_bound_div_one_sub_of_interval (mul_nonneg hl hh) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-rate*H)]
    nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hl hh)]
  linarith [Real.add_one_le_exp (-rate*L), mul_le_mul_of_nonneg_left hh' hl,
    mul_le_mul_of_nonneg_left hL hl]

theorem clock_ratio (a b x y : ℝ) (hb : 7/256 ≤ b) (ha : 0 ≤ a) (hu : a ≤ 5*b)
    (hx : |x-a| ≤ 5*(12/1000000)) (hy : |y-b| ≤ 12/1000000) :
    0 < y ∧ |x/y - a/b| < 1/200 := by
  have hp : 0 < b := by linarith
  have hq : 0 < y := by linarith [abs_le.mp hy]
  have hr : |a/b| ≤ 5 := by
    rw [abs_of_nonneg (div_nonneg ha hp.le), div_le_iff₀ hp]
    exact hu
  refine ⟨hq, ?_⟩
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq, div_lt_iff₀ hq]
  rw [show x-y*(a/b) = x-a - (y-b)*(a/b) by field_simp; ring]
  have he : |(y-b)*(a/b)| ≤ 12/1000000 * 5 := by
    rw [abs_mul]
    exact mul_le_mul hy hr (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans_lt (by linarith [abs_le.mp hy])

theorem mask_error (f : ℝ) (hf : 0 ≤ f) (hu : f ≤ 1) (m : ℕ) (hm : m ≤ 3) :
    |(1-f^2)^m - 1| ≤ 3*f^2 := by
  have h := one_add_mul_le_pow (by nlinarith : -2 ≤ -(f^2)) m
  rw [← sub_eq_add_neg (1:ℝ)] at h
  have hl : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have hh := pow_le_one₀ (by nlinarith : 0 ≤ 1 - f^2) (by nlinarith) (n := m)
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg f)], by nlinarith⟩

theorem expansion_error (f x y a b t : ℝ) (hf : 0 ≤ f) (hu : f ≤ 1/10)
    (hx : |x-a| ≤ 144*f^2) (hy : |y-b| ≤ 144*f^2)
    (ht : 0 ≤ t) (ht' : t ≤ 108*f^2) :
    |x + f*y + t - (a + f*b)| ≤ 400*f^2 := by
  have h : |f*(y-b)| ≤ 144*f^2 := by
    rw [abs_mul, abs_of_nonneg hf]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : f ≤ 1)).trans hy
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hx, abs_le.mp h, sq_nonneg f]

end DiscoCount
