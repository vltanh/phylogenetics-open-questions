module
public import StarPivot.Defs

public section

open scoped BigOperators

namespace StarPivot

theorem extinct_family_factor {k : ℕ} (delta : Fin k → ℝ) (rho : ℝ)
    (hρ : 0 ≤ rho ∧ rho < 1) (hδ : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    (∑' r : ℕ, (rho * ∏ i, delta i) ^ r) = 1 / (1 - rho * ∏ i, delta i) := by
  have hn : 0 ≤ ∏ i, delta i := Finset.prod_nonneg fun i _ => (hδ i).1
  have hl : ∏ i, delta i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hδ i).1) (fun i _ => (hδ i).2)
  have h : ‖rho * ∏ i, delta i‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ.1 hn)]
    exact (mul_le_of_le_one_right hρ.1 hl).trans_lt hρ.2
  simpa [one_div] using tsum_geometric_of_norm_lt_one h

theorem pivot_factorization {X : Type} {k : ℕ} (p0 : X → ℝ)
    (ell : Fin k → X → ℝ) (pivot : Fin k) (m : ℝ) (q : X → ℝ)
    (_hm : 0 < m) (hq : ∀ x, m * q x = p0 x * ell pivot x) (x : X) :
    p0 x * (∏ i, ell i x) = m * (q x * pivotWeight ell pivot x) := by
  have eq := Finset.mul_prod_erase Finset.univ (fun i => ell i x) (Finset.mem_univ pivot)
  unfold pivotWeight
  rw [← eq, ← mul_assoc, ← hq x, mul_assoc]

theorem augmented_weight {X H : Type} {k : ℕ}
    (p0 q : X → ℝ) (ell : Fin k → X → ℝ) (trace : Fin k → X → H → ℝ)
    (pivot : Fin k) (m : ℝ) (hm : 0 < m)
    (hq : ∀ x, m * q x = p0 x * ell pivot x)
    (hEll : ∀ i x, 0 < ell i x)
    (x : X) (h : Fin k → H) :
    posterior q (pivotWeight ell pivot) x * traceConditional ell trace x h =
      (p0 x * ∏ i, trace i x (h i)) / (m * evidence q (pivotWeight ell pivot)) := by
  have hv : q x * pivotWeight ell pivot x = (p0 x * ∏ i, ell i x) / m := by
    apply (eq_div_iff hm.ne').mpr
    rw [mul_comm _ m]
    exact (pivot_factorization p0 ell pivot m q hm hq x).symm
  rw [posterior, traceConditional, Finset.prod_div_distrib, hv]
  have hp : (∏ i, ell i x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hEll i x).ne'
  by_cases hE : evidence q (pivotWeight ell pivot) = 0
  · simp [hE]
  · field_simp

end StarPivot
