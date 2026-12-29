module

public import LevelOneTriples.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriplesChallenge

open LevelOneTriples

/-- The level-one reduction uses the source's LCA triple test. -/
theorem level_one_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, SemiBinary G (levelOneInstance n clauses).taxa ∧ LevelOne G ∧
        Agrees G (levelOneInstance n clauses) := by
  sorry

/-- Satisfying instances admit a normal binary witness with one reticulation. -/
theorem normal_one_reticulation_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, Binary G (levelOneInstance n clauses).taxa ∧ Normal G ∧ OneReticulation G ∧
        Agrees G (levelOneInstance n clauses) := by
  sorry

/-- At level zero every fixed maximum outdegree admits the same Boolean reduction. -/
theorem bounded_tree_reduction_correct (degree n : Nat) (clauses : List Clause)
    (hd : 2 ≤ degree) (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, DegreeBoundedTree G (treeInstance degree n clauses).taxa degree ∧
        Agrees G (treeInstance degree n clauses) := by
  sorry

end LevelOneTriplesChallenge
