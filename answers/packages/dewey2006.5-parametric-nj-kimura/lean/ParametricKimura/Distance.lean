import ParametricKimura.Defs

open Finset
open scoped BigOperators

namespace ParametricKimura

theorem kimura_log_products (p q r : ℝ) (h₁ : 0 < 1-2*q-p-r)
    (h₂ : 0 < 1-2*(p+r)) (h₃ : 0 < 1-2*(p+q)) (h₄ : 0 < 1-2*(q+r)) :
    corrected80 p q r = -Real.log ((1-2*q-p-r)^2*(1-2*(p+r))) / 4 ∧
      corrected81 p q r = -Real.log ((1-2*(p+q))*(1-2*(p+r))*(1-2*(q+r))) / 4 := by
  constructor
  · unfold corrected80
    rw [Real.log_mul (pow_pos h₁ _).ne' h₂.ne', Real.log_pow]
    ring
  · unfold corrected81
    rw [Real.log_mul (mul_pos h₃ h₂).ne' h₄.ne', Real.log_mul h₃.ne' h₂.ne']
    ring

theorem product_comparison {I : Type*} [Fintype I] (r : I → ℝ) (a : I → ℤ)
    (hr : ∀ i, 0 < r i) :
    (0 < ∑ i, (a i : ℝ) * Real.log (r i)) ↔ 1 < ∏ i, (r i)^(a i) := by
  have pos (i : I) : 0 < r i ^ a i := zpow_pos (hr i) _
  have product : 0 < ∏ i, r i ^ a i := prod_pos fun i _ => pos i
  rw [← Real.log_pos_iff product.le, Real.log_prod (fun i _ => (pos i).ne')]
  simp only [Real.log_zpow]

theorem log_series_interval (x : ℝ) (n : ℕ) (hx : 1 ≤ x) :
    truncatedLog x n ≤ Real.log x ∧ Real.log x ≤ truncatedLog x n + tailBound x n := by
  let z := (x-1)/(x+1)
  have den : 0 < x+1 := by linarith
  have nz : 0 ≤ z := div_nonneg (by linarith) den.le
  have small : z < 1 := (div_lt_one₀ den).mpr (by linarith)
  have ratio : (1+z)/(1-z) = x := by
    dsimp [z]
    field_simp
    ring
  have one : 0 < 1-z := sub_pos.mpr small
  have other : 0 < 1+z := by linarith
  let term := fun k : ℕ => 2 * z ^ (2*k+1) / (2*(k:ℝ)+1)
  have series : HasSum term (Real.log x) := by
    have log_eq : Real.log (1+z) - Real.log (1-z) = Real.log x := by
      rw [← Real.log_div other.ne' one.ne', ratio]
    rw [← log_eq]
    have hz : |z| < 1 := by simpa [abs_of_nonneg nz] using small
    convert Real.hasSum_log_sub_log_of_abs_lt_one hz using 1
    ext k
    unfold term
    ring
  have split : truncatedLog x n + ∑' k : ℕ, term (k+n) = Real.log x := by
    rw [← series.tsum_eq]
    exact series.summable.sum_add_tsum_nat_add n
  have rem_nonneg : 0 ≤ ∑' k : ℕ, term (k+n) := tsum_nonneg (fun k => by
    dsimp [term]
    positivity)
  let coeff := 2 * z ^ (2*n+1) / (2*(n:ℝ)+1)
  have square : z^2 < 1 := by nlinarith
  have dom (k : ℕ) : term (k+n) ≤ coeff * (z^2)^k := by
    have pz : 0 ≤ z ^ (2*n+1) * (z^2)^k := by positivity
    have order : (2*(n:ℝ)+1) ≤ 2*((k+n:ℕ):ℝ)+1 := by push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    calc
      _ = (2 * z ^ (2*n+1) * (z^2)^k) / (2*((k+n:ℕ):ℝ)+1) := by
        unfold term
        rw [show 2*(k+n)+1 = (2*n+1)+2*k by omega, pow_add, pow_mul]
        ring
      _ ≤ (2 * z ^ (2*n+1) * (z^2)^k) / (2*(n:ℝ)+1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) order
      _ = _ := by unfold coeff; ring
  have rem_le : (∑' k : ℕ, term (k+n)) ≤ tailBound x n := by
    calc
      _ ≤ ∑' k : ℕ, coeff * (z^2)^k :=
        (summable_nat_add_iff n).mpr series.summable |>.tsum_le_tsum dom
          ((summable_geometric_of_lt_one (by positivity) square).mul_left coeff)
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) square]
        unfold tailBound coeff z
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  constructor <;> linarith

theorem multiplicative_reduction (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a*b/c) = Real.log a + Real.log b - Real.log c := by
  rw [Real.log_div (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne']

end ParametricKimura
