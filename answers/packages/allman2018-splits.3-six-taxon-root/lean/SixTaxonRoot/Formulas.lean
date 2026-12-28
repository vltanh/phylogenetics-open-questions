module

public import SixTaxonRoot.Tables
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SixTaxonRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem split_3 (x y z w : ℝ) : splitProbability 3 x y z w =
    -(2 * w ^ 6 * x * y * z + 5 * w ^ 6 * x * y - 20 * w ^ 3 * x * y * z + 30 * w ^ 3 * x * z + 25 * x * y + 150 * x - 225)/225 := by
  rw [splitProbability, table_3]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_12 (x y z w : ℝ) : splitProbability 12 x y z w =
    -(2 * w ^ 6 * x * y * z + 5 * w ^ 6 * x * y - 20 * w ^ 3 * x * y * z + 30 * w ^ 3 * y * z + 25 * x * y + 150 * y - 225)/225 := by
  rw [splitProbability, table_12]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_48 (x y z w : ℝ) : splitProbability 48 x y z w =
    -(4 * w ^ 6 * x * y * z - 15 * w ^ 3 * x * z - 15 * w ^ 3 * y * z - 10 * w * x * y * z + 25 * w * x * z + 25 * w * y * z + 50 * w * z - 75)/75 := by
  rw [splitProbability, table_48]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_5 (x y z w : ℝ) : splitProbability 5 x y z w =
    -x * y * (2 * w ^ 6 * z + 5 * w ^ 6 + 10 * w ^ 3 * z - 50)/225 := by
  rw [splitProbability, table_5]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_17 (x y z w : ℝ) : splitProbability 17 x y z w =
    w * x * z * (2 * w ^ 5 * y + 5 * w ^ 2 - 10 * y + 25)/150 := by
  rw [splitProbability, table_17]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_20 (x y z w : ℝ) : splitProbability 20 x y z w =
    w * y * z * (2 * w ^ 5 * x + 5 * w ^ 2 - 10 * x + 25)/150 := by
  rw [splitProbability, table_20]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_7 (x y z w : ℝ) : splitProbability 7 x y z w =
    y * (2 * w ^ 6 * x * z + 5 * w ^ 6 * x - 20 * w ^ 3 * z - 25 * x + 50)/150 := by
  rw [splitProbability, table_7]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_13 (x y z w : ℝ) : splitProbability 13 x y z w =
    x * (2 * w ^ 6 * y * z + 5 * w ^ 6 * y - 20 * w ^ 3 * z - 25 * y + 50)/150 := by
  rw [splitProbability, table_13]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

theorem split_19 (x y z w : ℝ) : splitProbability 19 x y z w =
    -w * z * (4 * w ^ 5 * x * y + 20 * w ^ 2 * x * y - 15 * w ^ 2 * x - 15 * w ^ 2 * y - 30 * x * y + 75 * x + 75 * y - 150)/450 := by
  rw [splitProbability, table_19]
  norm_num [List.range_succ, List.getD, initialLeft, cherryWeight, transition,
    Nat.testBit_eq_decide_div_mod_eq]
  <;> ring

/-- The exact gap against root-adjacent cherry A. -/
theorem score_gap_left (x y z w : ℝ) :
    scoreC (fun a => splitProbability a x y z w) -
      scoreA (fun a => splitProbability a x y z w) =
    w * z * (1 - w) / 45 *
      (15 * (w + 1) * (2 * x + y) -
        2 * x * y * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3)) := by
  simp only [scoreA, scoreC, split_48, split_19, split_5, split_3, split_13, split_20]
  ring

/-- The exact gap against root-adjacent cherry B. -/
theorem score_gap_right (x y z w : ℝ) :
    scoreC (fun a => splitProbability a x y z w) -
      scoreB (fun a => splitProbability a x y z w) =
    w * z * (1 - w) / 45 *
      (15 * (w + 1) * (2 * y + x) -
        2 * y * x * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3)) := by
  simp only [scoreB, scoreC, split_48, split_19, split_5, split_12, split_7, split_17]
  ring

end SixTaxonRoot
