module
public import FanConflicts.Defs
public section
open scoped Classical
namespace FanConflicts

/-- Theorem 1. Threshold classes of an admissible matrix form the rooted hierarchy. -/
theorem normalize (n : ℕ) (hn : 2 ≤ n) (D : Matrix n) (hD : admissible D) :
    tree (decode D) ∧ encode (decode D) = rank D ∧
      ∀ o : Observation n, agrees D o ↔ treeAgrees (decode D) o := by
  sorry

/-- Theorem 1, inverse. Each standard hierarchy has one normalized code. -/
theorem inverse (n : ℕ) (hn : 2 ≤ n) (H : Hierarchy n) (hH : tree H) :
    admissible (encode H) ∧ rank (encode H) = encode H ∧ decode (encode H) = H := by
  sorry

/-- Corollary 2. Every score fibre has a bijection, including the optimum fibre. -/
theorem score_fibre (n : ℕ) (hn : 2 ≤ n) (w : Votes n) (s : ℕ) :
    Set.BijOn (encode (n := n))
      {H | tree H ∧ total (treeAgrees H) w = s}
      {D | admissible D ∧ rank D = D ∧ total (agrees D) w = s} := by
  sorry

end FanConflicts
