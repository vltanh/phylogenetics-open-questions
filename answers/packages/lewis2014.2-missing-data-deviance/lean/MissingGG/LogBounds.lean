module

public import MissingGG.Defs

@[expose] public section
namespace MissingGG
open scoped BigOperators

/-- A library-backed, explicit rational remainder bound; no floating point
constant is used by the certificate. The error is deliberately conservative. -/
theorem log_atanh_bounds (r : ℝ) (hr : 0 < r) (n : ℕ) :
    logApprox r n - logError r n ≤ Real.log r ∧
      Real.log r ≤ logApprox r n + logError r n := by
  let z := (r-1)/(r+1)
  have hd : 0 < r+1 := by linarith
  have hzlo : -1 < z := by
    dsimp [z]
    apply (lt_div_iff₀ hd).mpr
    linarith
  have hzhi : z < 1 := by
    dsimp [z]
    apply (div_lt_iff₀ hd).mpr
    linarith
  have hz : |z| < 1 := abs_lt.mpr ⟨hzlo,hzhi⟩
  have he : (1+z)/(1-z) = r := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    dsimp [z]
    field_simp [ne_of_gt hd] <;> ring
  have hb := Real.sum_range_sub_log_div_le hz n
  rw [he] at hb
  have hlo := (abs_le.mp hb).1
  have hhi := (abs_le.mp hb).2
  push_cast at hlo hhi
  dsimp [logApprox,logError]
  change 2 * (∑ i ∈ Finset.range n, z^(2*i+1)/(2*(i : ℝ)+1)) -
      2*|z|^(2*n+1)/(1-z^2) ≤ Real.log r ∧
    Real.log r ≤ 2 * (∑ i ∈ Finset.range n, z^(2*i+1)/(2*(i : ℝ)+1)) +
      2*|z|^(2*n+1)/(1-z^2)
  rw [mul_div_assoc]
  constructor <;> linarith

/-- Range reduction uses r/2^k; the witness has 1<=r<2, so eight terms suffice. -/
theorem log_reduction_bounds (r : ℝ) (hr : 0 < r) (k n : ℕ) :
    logApprox r n - (k : ℝ)*logApprox 2 n -
      (logError r n + (k : ℝ)*logError 2 n) ≤ Real.log (r/2^k) ∧
    Real.log (r/2^k) ≤ logApprox r n - (k : ℝ)*logApprox 2 n +
      (logError r n + (k : ℝ)*logError 2 n) := by
  have hrb := log_atanh_bounds r hr n
  have h2b := log_atanh_bounds 2 (by norm_num) n
  rw [Real.log_div (ne_of_gt hr) (by positivity), Real.log_pow]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hklo := mul_le_mul_of_nonneg_left h2b.1 hk
  have hkhi := mul_le_mul_of_nonneg_left h2b.2 hk
  constructor <;> linarith [hrb.1,hrb.2]

/-- Summing the root state on two positive equal-input DNA branches. -/
theorem jc_pair_formula (r : ℝ) (a b : Fin 4) :
    jcPair r a b = if a=b then (1+3*r^2)/16 else (1-r^2)/16 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [jcPair,jcTransition,Fin.sum_univ_succ] <;> ring

theorem jc_observed_marginal (r : ℝ) (a : Fin 4) :
    (∑ b : Fin 4, jcPair r a b) = 1/4 := by
  fin_cases a <;> simp [jc_pair_formula,Fin.sum_univ_succ] <;> ring

end MissingGG
