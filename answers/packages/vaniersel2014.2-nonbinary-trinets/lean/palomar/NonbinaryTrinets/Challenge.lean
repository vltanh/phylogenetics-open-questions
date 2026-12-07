module

public import NonbinaryTrinets.Defs

set_option autoImplicit false

public section

namespace NonbinaryTrinets

open scoped BigOperators

theorem tower_port_lsa (n m : ℕ) (Y : Finset ℕ)
    (subset : Y ⊆ (tower n m).labels) (size : 2 ≤ Y.card) :
    LSA (tower n m) Y (port n m) := by
  sorry

theorem tower_not_root_recoverable (n m : ℕ) (size : 3 ≤ n) (positive : 1 ≤ m) :
    ¬ RootRecoverable (tower n m) := by
  sorry

theorem tower_distinct (n m k : ℕ) (_size : 3 ≤ n) (distinct : m ≠ k) :
    ¬ Iso (tower n m) (tower n k) := by
  sorry

theorem tower_same_trinets (n m : ℕ) : SameTrinets (tower n m) (tower n 0) := by
  sorry

theorem tower_stage_rank (n m i : ℕ) (hi : i < m) :
    Rank (tower n m).toDigraph (stageVertices n i) = 2 := by
  sorry

theorem tower_stage_outgoing (n m i : ℕ) (hi : i < m) :
    Outgoing (tower n m).toDigraph (stageVertices n i) =
      if i + 1 < m then
        {(port n (i+1), port n (i+1) + 1), (port n (i+1), port n (i+1) + 2)}
      else starArcs (port n m) (Finset.range n) := by
  sorry

end NonbinaryTrinets
