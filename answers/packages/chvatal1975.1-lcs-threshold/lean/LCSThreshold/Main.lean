module
public import LCSThreshold.Tail
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical


theorem mean_le_constant {n : ℕ} (hn : 0 < n) : normalizedExpectation n ≤ lcsConstant := by
  exact le_of_not_gt fun h => lt_irrefl _ ((finite_threshold_witness _).mpr ⟨n,hn,h⟩)

theorem optimal_score_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) :
    uniformProbability (fun a : Sample n m =>
      normalizedExpectation n + t ≤ optimalScore a) ≤
        Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  exact tail_bound hn hm _ t ht (fun _ h => h)

theorem feasible_score_threshold {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (score : Sample n m → ℝ) (hscore : ∀ a, score a ≤ optimalScore a)
    (r t : ℝ) (ht : 0 ≤ t) (hnull : lcsConstant ≤ r) :
    uniformProbability (fun a : Sample n m => r + t ≤ score a) ≤
      Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  refine tail_bound hn hm _ t ht ?_
  intro a hit
  exact (add_le_add_left ((mean_le_constant hn).trans hnull) t).trans (hit.trans (hscore a))

theorem lower_confidence_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (score : Sample n m → ℝ) (hscore : ∀ a, score a ≤ optimalScore a)
    (t : ℝ) (ht : 0 ≤ t) :
    uniformProbability (fun a : Sample n m => lcsConstant < score a - t) ≤
      Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  refine tail_bound hn hm _ t ht ?_
  intro a hit
  have ha : lcsConstant < score a - t := hit
  linarith only [ha,mean_le_constant hn,hscore a]

theorem fixed_design_error (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (4 / 5 : ℝ) + 1 / 250 ≤ optimalScore a) ≤ Real.exp (-(524288 / 15625 : ℝ)) := by
  have h := feasible_score_threshold (n:=8192) (m:=256) (by decide) (by decide)
    optimalScore (fun _ => le_rfl) _ (1/250) (by norm_num) hnull
  convert h using 2
  norm_num

end LCSThreshold
