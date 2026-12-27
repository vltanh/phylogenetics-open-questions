module
public import ResetClock.Pair
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem bovineTable :
    (∑ i, ∑ j, bovine i j) = 1601 ∧ bowker bovine = 7405793 / 258951 ∧
    (0.463:ℝ)+0.441 = 0.904 ∧ (0.401:ℝ)+0.406 = 0.807 ∧
      (0.807:ℝ) < 0.904 ∧ (0.904:ℝ) < 1.09 := by
  norm_num [Base, Fin.sum_univ_succ, bovine, bowker, diffTerm]

theorem humanTable :
    (∑ i, ∑ j, human i j) = 1601 ∧ bowker human = 38517608802 / 289422749 ∧
    133 ≤ bowker human ∧ bowker human < 133.5 := by
  norm_num [Base, Fin.sum_univ_succ, human, bowker, diffTerm]

theorem calibrationChange :
    (12.56:ℝ) - 5.0 = 7.56 ∧ (11.5:ℝ) - 5.2 = 6.3 ∧
    (12.56:ℝ) > 2 * 5.0 ∧ (11.5:ℝ) > 2 * 5.2 := by
  norm_num

end ResetClock
