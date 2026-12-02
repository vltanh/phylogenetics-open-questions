import NonbinaryTrinets.Defs

namespace NonbinaryTrinets

variable {V L : Type} [DecidableEq V] [DecidableEq L]

theorem lsa_core (N : Network V L) (d : V) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (lsa : LSA N N.labels d) :
    (Prefix N d).vertices ∩ (Core N d).vertices = {d} ∧
    (Prefix N d).arcs ∪ (Core N d).arcs = N.arcs ∧
    Disjoint (Prefix N d).arcs (Core N d).arcs ∧
    RootRecoverable (Core N d) ∧ SameTrinets N (Core N d) := by
  sorry

theorem tower_collision (n m : ℕ) (size : 3 ≤ n) (positive : 1 ≤ m) :
    Normalized (tower n m) ∧
    BlockRecoverable (tower n m) ∧ ExactLevelTwo (tower n m) ∧
    ¬ RootRecoverable (tower n m) ∧
    Normalized (tower n 0) ∧ BlockRecoverable (tower n 0) ∧
    TreeChild (tower n 0) ∧ SameTrinets (tower n m) (tower n 0) := by
  sorry

theorem tower_distinct (n m k : ℕ) (size : 3 ≤ n) (distinct : m ≠ k) :
    ¬ Iso (tower n m) (tower n k) := by
  sorry

theorem root_to_block (N : Network V L) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (recoverable : RootRecoverable N) :
    BlockRecoverable N := by
  sorry

theorem separated_equivalence (N : Network V L) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (separated : Separated N) :
    BlockRecoverable N ↔ RootRecoverable N := by
  sorry

theorem rank_of_invisible_prefix (N : Network V L) (d : V) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (lsa : LSA N N.labels d) (below_root : d ≠ N.root) :
    ∃ B, IsBlock (Prefix N d) B ∧ IsBlock N.toDigraph B ∧ 2 ≤ Rank (Prefix N d) B := by
  sorry

theorem tree_child_root (N : Network V L) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (tree_child : TreeChild N) :
    RootRecoverable N := by
  sorry

end NonbinaryTrinets
