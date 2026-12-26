module
public import StretchRates.Correlations
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def mixed (w p : I → ℝ) (b : ℝ) (k n : ℕ) :=
  ∑ i, w i * p i ^ k * paths w b (List.replicate n p) i

theorem mixed_start (w p : I → ℝ) (b : ℝ) (n : ℕ) :
    mixed w p b 0 n = run w p b n := by
  simp [mixed,run,mean]

theorem mixed_last (w p : I → ℝ) (b : ℝ) (k : ℕ) (hw : Law w) :
    mixed w p b k 1 = moment w p (k+1) := by
  simp [mixed,moment,mean,end_one w p b hw,pow_succ,mul_assoc]

theorem transition (w p : I → ℝ) (b : ℝ) (k n : ℕ) :
    mixed w p b k (n+1) = b * mixed w p b (k+1) n +
      (1-b) * run w p b n * moment w p (k+1) := by
  unfold mixed run moment
  rw [List.replicate_succ,mul_sum,mean,mean,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [paths,predict,mean,pow_succ]
  ring

theorem recover_moments (w p : I → ℝ) (v q : J → ℝ) (b : ℝ)
    (hw : Law w) (hv : Law v) (mem : b ≠ 0) (N : ℕ)
    (equal : ∀ n ≤ N, run w p b n = run v q b n) :
    ∀ k ≤ N, moment w p k = moment v q k := by
  have h (k n : ℕ) (ok : k + n ≤ N) : mixed w p b k n = mixed v q b k n := by
    induction k generalizing n with
    | zero => rw [mixed_start,mixed_start,equal n (by omega)]
    | succ k ih =>
      have m := ih 1 (by omega)
      rw [mixed_last _ _ _ _ hw,mixed_last _ _ _ _ hv] at m
      have t := ih (n+1) (by omega)
      rw [transition,transition,m,equal n (by omega)] at t
      exact mul_left_cancel₀ mem (add_right_cancel t)
  intro k hk
  simpa [mixed,paths,moment,mean] using h k 0 (by omega)

end StretchRates
