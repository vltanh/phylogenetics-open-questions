module

public import OmaParallel.Defs

public section

namespace OmaParallelChallenge

open scoped BigOperators

theorem empty_pair_step_resets_lane (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old : PairMove) (nonnegative : 0 ≤ opening) :
    suffixCost matrix opening a b old ≤ suffixCost matrix opening a b (false, false) := by
  sorry

theorem lower_bound_vanishes_at_goal {k : ℕ} (p : AlignmentInput k) (x : Prefix k)
    (final : completePrefix p x) : lowerBound p x = 0 := by
  sorry

theorem transition_increases_priority {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (u v : V) (g c : ℤ) (h : (v, c) ∈ G.arcs u) :
    earlier (key G ⟨u, g, none⟩) (key G ⟨v, g + c, some u⟩) := by
  sorry

theorem route_preserves_lower_bound {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (s t : V) (g : ℤ) (path : List V) (h : Route G s t g path) :
    G.heuristic s ≤ g + G.heuristic t := by
  sorry

theorem prefixes_of_bounded_goal_are_admitted {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (s t : V) (initialCost remaining upper : ℤ) (path : List V)
    (route : Route G s t remaining path) (goal : G.rank t = G.targetRank)
    (bound : initialCost + remaining ≤ upper) : initialCost + G.heuristic s ≤ upper := by
  sorry

theorem generated_candidates_have_later_keys {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (bound : Option ℤ) (e next : Label V)
    (h : next ∈ successors G bound e) : earlier (key G e) (key G next) := by
  sorry

theorem reconciliation_is_associative {V : Type} (G : SearchGraph V) (a b c : Label V) :
    chooseLabel G (chooseLabel G a b) c = chooseLabel G a (chooseLabel G b c) := by
  sorry

theorem reconciliation_is_commutative {V : Type} (G : SearchGraph V)
    (h : Function.Injective G.identity) (a b : Label V) (state : a.state = b.state) :
    chooseLabel G a b = chooseLabel G b a := by
  sorry

theorem pair_suffix_is_consistent {k : ℕ} (p : AlignmentInput k) (x : Prefix k) (a : Mask k)
    (zeroGap : p.matrix none none = 0) (opening : 0 ≤ p.opening)
    (weights : ∀ i j, 0 ≤ p.weight i j) (step : allowed p x a) :
    lowerBound p x ≤ stepCost p x a + lowerBound p (destination x a) := by
  sorry

theorem nonempty_mask_increases_rank {k : ℕ} (x : Prefix k) (a : Mask k)
    (nonempty : a ≠ zeroMask k) : lengthRank x < lengthRank (destination x a) := by
  sorry

theorem oma_step_increases_priority {k : ℕ} (p : AlignmentInput k)
    (x : Prefix k) (a : Mask k) (g : ℤ) (zeroGap : p.matrix none none = 0)
    (opening : 0 ≤ p.opening) (weights : ∀ i j, 0 ≤ p.weight i j)
    (step : allowed p x a) :
    earlier (g + lowerBound p x, lengthRank x)
      (g + stepCost p x a + lowerBound p (destination x a), lengthRank (destination x a)) := by
  sorry

end OmaParallelChallenge
