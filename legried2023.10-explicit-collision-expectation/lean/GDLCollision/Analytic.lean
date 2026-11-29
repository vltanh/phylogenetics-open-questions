module

public import GDLCollision.Coefficients
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

open Finset
namespace GDLCollision
noncomputable section

/-- The real dilogarithm on its power-series domain. -/
def dilog (x : ℝ) : ℝ := ∑' m : ℕ, x ^ (m + 1) / ((m : ℝ) + 1) ^ 2

def kernelSeries (q w z : ℝ) : ℝ :=
  ∑' m : ℕ, momentCoeff q w m * z ^ (m + 1) / ((m : ℝ) + 1) ^ 2

theorem summable_dilog {x : ℝ} (hx : |x| < 1) :
    Summable (fun m : ℕ => x ^ (m + 1) / ((m : ℝ) + 1) ^ 2) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun m => ?_
  have hm : 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    ‖x ^ (m + 1) / ((m : ℝ) + 1) ^ 2‖ =
        |x| ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
      simp [norm_div, Real.norm_eq_abs]
    _ ≤ |x| ^ (m + 1) := by exact div_le_self (by positivity) hm
    _ ≤ |x| ^ m := by
      simpa [pow_succ] using mul_le_of_le_one_right (by positivity : 0 ≤ |x| ^ m) hx.le

theorem hasSum_dilog {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ => x ^ (m + 1) / ((m : ℝ) + 1) ^ 2) (dilog x) :=
  (summable_dilog hx).hasSum

theorem kernel_term_closed (q w z : ℝ) (m : ℕ) (hw : w ≠ 0) (hd : w - q ≠ 0) :
    momentCoeff q w m * z ^ (m + 1) / ((m : ℝ) + 1) ^ 2 =
      (2 * q / (w - q) ^ 2) *
        ((q * z) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 -
          (w * z) ^ (m + 1) / ((m : ℝ) + 1) ^ 2) +
      ((q + w) / (w * (w - q))) *
        ((w * z) ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  calc
    _ = ((w - q) ^ 2 * momentCoeff q w m) * z ^ (m + 1) /
        ((w - q) ^ 2 * ((m : ℝ) + 1) ^ 2) := by field_simp
    _ = _ := by
      rw [momentCoeff_scaled]
      simp only [mul_pow, pow_succ]
      field_simp
      <;> ring1

theorem hasSum_kernel (q w z : ℝ) (hw : w ≠ 0) (hd : w - q ≠ 0)
    (hqz : |q * z| < 1) (hwz : |w * z| < 1) :
    HasSum (fun m : ℕ => momentCoeff q w m * z ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
      (2 * q / (w - q) ^ 2 * (dilog (q * z) - dilog (w * z)) -
        (q + w) / (w * (w - q)) * Real.log (1 - w * z)) := by
  have h := (((hasSum_dilog hqz).sub (hasSum_dilog hwz)).mul_left
    (2 * q / (w - q) ^ 2)).add
      ((Real.hasSum_pow_div_log_of_abs_lt_one hwz).mul_left ((q + w) / (w * (w - q))))
  convert h using 1
  · ext m
    exact kernel_term_closed q w z m hw hd
  · ring1

theorem kernelSeries_closed (q w z : ℝ) (hw : w ≠ 0) (hd : w - q ≠ 0)
    (hqz : |q * z| < 1) (hwz : |w * z| < 1) :
    kernelSeries q w z =
      2 * q / (w - q) ^ 2 * (dilog (q * z) - dilog (w * z)) -
        (q + w) / (w * (w - q)) * Real.log (1 - w * z) :=
  (hasSum_kernel q w z hw hd hqz hwz).tsum_eq

theorem hasSum_kernel_diagonal (q z : ℝ) (h : |q * z| < 1) :
    HasSum (fun m : ℕ => momentCoeff q q m * z ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
      (z / (1 - q * z)) := by
  have hg := (hasSum_geometric_of_abs_lt_one h).mul_left z
  convert hg using 1
  · ext m
    rw [momentCoeff_diagonal]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [pow_succ, mul_pow]
    field_simp
    <;> ring1
  · simp [div_eq_mul_inv]

theorem kernelSeries_diagonal (q z : ℝ) (h : |q * z| < 1) :
    kernelSeries q q z = z / (1 - q * z) :=
  (hasSum_kernel_diagonal q z h).tsum_eq

end
end GDLCollision
