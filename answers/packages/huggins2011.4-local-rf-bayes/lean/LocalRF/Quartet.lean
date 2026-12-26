import LocalRF.Main
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace LocalRF

open Finset

theorem quartet_star_risk (C : ℝ) :
    risk quartetWeights quartetTrees C ∅ = min 1 C := by
  norm_num [risk, quartetWeights, quartetTrees, dist, mismatch, Fin.sum_univ_succ] <;> ring

theorem quartet_binary_risk (C : ℝ) (i : Fin 3) (hC : 0 ≤ C) :
    risk quartetWeights quartetTrees C {i} = (2 / 3 : ℝ) * min 2 C := by
  fin_cases i <;>
    norm_num [risk, quartetWeights, quartetTrees, dist, mismatch,
      Fin.sum_univ_succ, Finset.filter_eq', min_eq_left hC] <;> ring

/-- Exact switch: C=3/2 for raw distance, or K=3/4 for normalized RF. -/
theorem quartet_boundary (C : ℝ) (hC : 0 < C) :
    min 1 C ≤ (2 / 3 : ℝ) * min 2 C ↔ (3 / 2 : ℝ) ≤ C := by
  by_cases h1 : C ≤ 1
  · have h2 : C ≤ 2 := by linarith
    rw [min_eq_right h1, min_eq_right h2]
    constructor <;> intro h <;> nlinarith
  · have h1' : 1 ≤ C := le_of_lt (lt_of_not_ge h1)
    rw [min_eq_left h1']
    by_cases h2 : C ≤ 2
    · rw [min_eq_right h2]
      constructor <;> intro h <;> nlinarith
    · have h2' : 2 ≤ C := le_of_lt (lt_of_not_ge h2)
      rw [min_eq_left h2']
      constructor <;> intro h <;> nlinarith

end LocalRF
