module

public import LSTExtremum.Construction

@[expose] public section

namespace LSTExtremumChallenge

open LSTExtremum

/-- Sharp maximum over actual finite blob-tree codes, with all-order attainment. -/
theorem largest_lst_score (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {s : ℤ | ∃ C : Cactus, taxa C = n ∧ lstScore C = s} (maximum n) := by
  exact LSTExtremum.largest_lst_score n hn

/-- Complete equality criterion for every code. -/
theorem score_eq_maximum_iff (C : Cactus) :
    lstScore C = maximum (taxa C) ↔ ExtremalStructure C := by
  exact LSTExtremum.score_eq_maximum_iff C

/-- Quantitative control of non-extremal local features. -/
theorem near_maximum_obstructions (C : Cactus) (q : ℕ)
    (h : maximum (taxa C) - q ≤ lstScore C) :
    9 * triangles C + squares C + 13 * excess C + 11 * links C ≤ 7 * q + 6 := by
  exact LSTExtremum.near_maximum_obstructions C q h

/-- Residue classification of the cycle counts of maximizers. -/
theorem extremal_residue (C : Cactus) (h : ExtremalStructure C) :
    squares C + 3 * (2 * trees C + 1 - cycles C) =
      7 * target (taxa C) + 5 - taxa C := by
  exact LSTExtremum.extremal_residue C h

end LSTExtremumChallenge
