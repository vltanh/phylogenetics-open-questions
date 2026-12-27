module
public import LCSThreshold.Grid
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical


theorem diagonal_bound (n : ℕ) (s : ℝ) (hs : 0 < s) :
    s * (2 * avg (diagonal (n := n)) - expectedLcs n) ≤
      Real.log (n+1) + n*s^2/4 := by
  simpa using grid_bound n 0 s hs

theorem transfer_estimate (n : ℕ) (hn : 0 < n) (s R K : ℝ) (hs : 0 < s)
    (certificate : R ≤ avg (diagonal (n := n)) + K) :
    (2*(R-K) - (Real.log (n+1) + n*s^2/4)/s) / n ≤ normalizedExpectation n := by
  have h := (le_div_iff₀ hs).mpr
    (show (2 * avg (diagonal (n := n)) - expectedLcs n) * s ≤
      Real.log (n+1) + n*s^2/4 by rw [mul_comm]; exact diagonal_bound n s hs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [h, certificate]

theorem finite_transfer (n : ℕ) (hn : n = 2^30)
    (certificate : ((n:ℝ)-24)*(429603489/2^30) ≤ avg (diagonal (n := n)) + 32) :
    (80005:ℝ)/100000 < normalizedExpectation n ∧ (80005:ℝ)/100000 < lcsConstant := by
  have pos : 0 < n := by rw [hn]; norm_num
  have step := transfer_estimate n pos (1/3600) _ _ (by norm_num) certificate
  have log : Real.log ((n:ℝ)+1) < 21 := by
    have one := Real.log_le_sub_one_of_pos (show 0 < 1+(1:ℝ)/2^30 by norm_num)
    rw [hn]
    push_cast
    rw [show (1073741824:ℝ)+1 = 2^30 * (1+1/2^30) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9,one]
  have small : (80005:ℝ)/100000 < normalizedExpectation n := by
    apply lt_of_lt_of_le _ step
    apply (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mpr
    rw [hn] at log ⊢
    push_cast at log ⊢
    norm_num [div_eq_mul_inv] at log ⊢
    linarith only [log]
  exact ⟨small,(finite_threshold_witness _).mpr ⟨n,pos,small⟩⟩

end LCSThreshold
