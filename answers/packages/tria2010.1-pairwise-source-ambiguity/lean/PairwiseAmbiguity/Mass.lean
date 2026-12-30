module

public import PairwiseAmbiguity.Histogram

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical
open Real

private theorem log_factorial_upper (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    log (n.factorial : ℝ) ≤ 1 + log (√(m : ℝ)) + n * log (n : ℝ) - n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (by positivity) (by positivity), log_exp, log_div (by positivity) (by positivity), log_exp,
      log_sqrt (by norm_num), log_mul (by norm_num) (by positivity)] at h
  have le := log_le_log (x := ((k+1 : ℕ) : ℝ)) (y := m) (by positivity) (by exact_mod_cast hnm)
  rw [log_sqrt (by positivity)]
  linarith

private theorem entropy_term (n m p K : ℝ) (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (hc : |n - m * p| ≤ K * √m) :
    n * (log n - log m - log p) ≤ n - m * p + K^2 / p := by
  have h := log_le_sub_one_of_pos (x := n / (m*p)) (by positivity)
  rw [log_div (by positivity) (by positivity), log_mul hm.ne' hp.ne', ← sub_sub] at h
  refine (mul_le_mul_of_nonneg_left h hn.le).trans ?_
  have hs := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
  rw [mul_pow, Real.sq_sqrt hm.le] at hs
  calc
    _ = n - m*p + (n - m*p)^2 / (m*p) := by field_simp; ring
    _ ≤ n - m*p + K^2 / p := by
      apply add_le_add_right
      rw [div_le_div_iff₀ (by positivity) hp]
      nlinarith [mul_le_mul_of_nonneg_right hs hp.le]

private theorem log_cell (n m : ℕ) (p K : ℝ) (hn : 0 < n) (hnm : n ≤ m)
    (hp : 0 < p) (hc : |(n : ℝ) - m * p| ≤ K * √m) :
    (m : ℝ)*p - (1 + K^2/p) - log (√(m : ℝ)) - n * log (m : ℝ) ≤
      log (p ^ n / (n.factorial : ℝ)) := by
  have hm := hn.trans_le hnm
  have h := entropy_term n m p K (by positivity) (by positivity) hp hc
  rw [log_div (by positivity) (by positivity), log_pow]
  linarith [log_factorial_upper n m hn hnm]

variable {I : Type} [Fintype I]

/-- `lem:central` A central histogram has a uniform Stirling lower bound. -/
theorem central_mass (p : I → ℝ) (hp : law p) (K : ℝ) (m : ℕ) (hm : 0 < m)
    (h : I → ℕ) (hc : central p K m h) :
    Real.exp (Real.log (2 * Real.pi) / 2 - ∑ i, (1 + K^2 / p i)) * Real.sqrt m ≤
      fiberMass p m h * (Real.sqrt m)^Fintype.card I := by
  have pos (i : I) := (hp.1 i)
  have prod : 0 < ∏ i, p i ^ h i / ((h i).factorial : ℝ) := by
    apply prod_pos
    intro i _
    have := pos i
    positivity
  rw [histogram_mass p m h hc.1]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp,
      log_mul (y := (√(m : ℝ))^Fintype.card I) (by positivity) (by positivity),
      log_mul (by positivity) prod.ne',
      log_pow, log_prod (fun i _ => by have := pos i; positivity)]
  have bound := sum_le_sum (s := univ) (fun i _ => log_cell (h i) m (p i) K
    (hc.2 i).1 (hc.1 ▸ single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i))
    (pos i) (hc.2 i).2)
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, hp.2, sum_const,
      card_univ, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum, hc.1] at bound
  rw [log_sqrt (by positivity)] at bound ⊢
  linarith [Stirling.le_log_factorial_stirling hm.ne']

end PairwiseAmbiguity
