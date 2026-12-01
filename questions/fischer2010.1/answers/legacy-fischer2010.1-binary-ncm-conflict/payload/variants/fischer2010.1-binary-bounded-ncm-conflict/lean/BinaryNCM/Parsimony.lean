module

public import BinaryNCM.Defs

/-! The parsimony comparison over every one of the 26 topologies. -/
@[expose] public section
namespace BinaryNCM

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def scoreTable : Topology → Fin 4 → ℕ :=
  ![
    ![1, 2, 2, 1],
    ![1, 2, 2, 2],
    ![1, 2, 2, 2],
    ![2, 2, 1, 2],
    ![2, 2, 2, 2],
    ![2, 2, 2, 2],
    ![2, 1, 2, 2],
    ![2, 1, 2, 2],
    ![2, 1, 2, 2],
    ![2, 2, 2, 2],
    ![2, 2, 1, 2],
    ![2, 2, 2, 1],
    ![2, 2, 2, 2],
    ![2, 2, 1, 2],
    ![2, 2, 2, 1],
    ![1, 2, 2, 2],
    ![2, 2, 2, 2],
    ![2, 1, 2, 2],
    ![2, 2, 2, 2],
    ![2, 2, 2, 2],
    ![2, 2, 1, 2],
    ![2, 2, 2, 2],
    ![2, 2, 2, 1],
    ![2, 2, 2, 2],
    ![2, 2, 2, 2],
    ![2, 2, 2, 2]
  ]

theorem score_table : ∀ t : Topology, ∀ j : Fin 4,
    siteScore t (pattern j) = scoreTable t j := by
  decide

theorem base_score (B : ℕ) : dataScore B 0 = 5 * B + 2 := by
  simp [dataScore, score_table, scoreTable]
  omega

theorem alternative_score (B : ℕ) : dataScore B 1 = 5 * B + 3 := by
  simp [dataScore, score_table, scoreTable]
  omega

theorem strict_mp (B : ℕ) {t : Topology} (ht : t ≠ 0) :
    dataScore B 0 < dataScore B t := by
  fin_cases t <;>
    simp [dataScore, score_table, scoreTable] at * <;> omega

/-- Theorem 1(a): the unique global MP topology is ab/cd, with singleton e. -/
theorem unique_mp (B : ℕ) (t : Topology) : IsMP B t ↔ t = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt (strict_mp B hn)) (h 0)
  · rintro rfl s
    by_cases hs : s = 0
    · subst s
      exact le_rfl
    · exact (strict_mp B hs).le

end BinaryNCM
