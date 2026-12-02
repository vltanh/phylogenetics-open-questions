module

public import NniCompatibility.Defs

@[expose] public section

namespace NniCompatibilityChallenge

open NniCompatibility

variable {n : ℕ}

/-- Theorem 1, expressed with a matching witness for any path. -/
theorem path_gives_ordered_matching (omitted : Fin n) (T R : Family n) (L : ℕ)
    (route : PathOfLength omitted T R L) :
    ∃ M : Finset (SplitPair n),
      IsMatching T R M ∧ Orderable M ∧ 2 * SplitCount T R ≤ L + M.card := by
  sorry

/-- Theorem 2, equivalence of equality in the distance bound and uniqueness. -/
theorem split_count_path_iff_unique_perfect (omitted : Fin n) (T R : Family n)
    (source : TreeSplits omitted T) (target : TreeSplits omitted R) :
    PathOfLength omitted T R (SplitCount T R) ↔ UniquePerfect T R := by
  sorry

/-- Theorem 2, termination of the one-sided degree-one peeling procedure. -/
theorem unique_perfect_iff_complete_peeling (omitted : Fin n) (T R : Family n)
    (source : TreeSplits omitted T) (target : TreeSplits omitted R) :
    UniquePerfect T R ↔ ∃ moves, Peeling (T \ R) (R \ T) moves := by
  sorry

/-- Theorem 2, any successful peeling order describes an optimal path. -/
theorem complete_peeling_lifts (omitted : Fin n) (T R : Family n)
    (source : TreeSplits omitted T) (target : TreeSplits omitted R)
    (moves : List (SplitPair n)) (run : Peeling (T \ R) (R \ T) moves) :
    moves.length = SplitCount T R ∧ FollowsReplacements omitted T R moves := by
  sorry

end NniCompatibilityChallenge
