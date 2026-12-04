import TailOneProposals.Defs

set_option autoImplicit false

open scoped BigOperators

namespace TailOneProposalsChallenge

open TailOneProposals

/-- The distance in Janssen et al.'s delete/subdivide intermediate graph. -/
theorem distance_one_endpoints (N : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (ht : target ∈ N.arcs)
    (he : target ≠ moving) (hp : target ≠ (p,moving.1)) (hc : target ≠ (moving.1,c)) :
    PublishedDistanceOne N moving target ↔ Incident p target ∨ Incident c target := by
  sorry

/-- Each non-null valid descriptor has exactly one slot. -/
theorem slot_unique (N N' : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (S : Slots N moving p c)
    (good : TailOne N N' (moving,target)) :
    ∃! slot, S.decode slot = some (moving,target) := by
  sorry

/-- The unchanged moving arc and the suppressed source arc give the inverse. -/
theorem reverse_valid (N N' : Network) (valid : N.valid)
    (moving target : Arc) (p c : ℕ) (pruned : Pruning N moving p c)
    (good : TailOne N N' (moving,target)) :
    TailOne N' N (moving,(p,c)) ∧ Pruning N' moving target.1 target.2 := by
  sorry

/-- Sharp upper bound for all distinct fully labelled transition endpoints. -/
theorem multiplicity_two (N N' : Network) (valid : N.valid) :
    (descriptors N N').card ≤ 2 := by
  sorry

theorem sharp_three_leaf_tree :
    tree.valid ∧ rotatedTree.valid ∧
    descriptors tree rotatedTree = {((2,5),(0,1)),((1,3),(2,4))} := by
  sorry

/-- Summing the symmetric labelled kernel over two classes. -/
theorem quotient_mass (X : Type) [DecidableEq X] (U V : Finset X)
    (Q : X → X → ℝ) (forward backward : ℝ) (symm : ∀ x y, Q x y = Q y x)
    (rowU : ∀ x ∈ U, ∑ y ∈ V, Q x y = forward)
    (rowV : ∀ y ∈ V, ∑ x ∈ U, Q y x = backward) :
    (U.card : ℝ) * forward = V.card * backward := by
  sorry

end TailOneProposalsChallenge
