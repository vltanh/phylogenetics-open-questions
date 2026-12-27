import TailOneProposals.Defs

set_option autoImplicit false

open scoped BigOperators

namespace TailOneProposals

theorem distance_one_endpoints (N : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (ht : target ∈ N.arcs)
    (he : target ≠ moving) (hp : target ≠ (p,moving.1)) (hc : target ≠ (moving.1,c)) :
    PublishedDistanceOne N moving target ↔ Incident p target ∨ Incident c target := by
  sorry

theorem slots_exist (N : Network) (valid : N.valid) (moving : Arc)
    (p c : ℕ) (h : Pruning N moving p c) : Nonempty (Slots N moving p c) := by
  sorry

theorem slot_unique (N N' : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (S : Slots N moving p c)
    (good : TailOne N N' (moving,target)) :
    ∃! slot, S.decode slot = some (moving,target) := by
  sorry

theorem reverse_valid (N N' : Network) (valid : N.valid)
    (moving target : Arc) (p c : ℕ) (pruned : Pruning N moving p c)
    (good : TailOne N N' (moving,target)) :
    TailOne N' N (moving,(p,c)) ∧ Pruning N' moving target.1 target.2 := by
  sorry

theorem moved_tail_incident_removed (N N' : Network) (valid : N.valid)
    (moving target : Arc) (good : TailOne N N' (moving,target)) :
    ∃ e ∈ N.arcs \ N'.arcs, Incident moving.1 e := by
  sorry

theorem three_leaf_collision :
    tree.valid ∧ rotatedTree.valid ∧
    TailOne tree rotatedTree ((2,5),(0,1)) ∧
    TailOne tree rotatedTree ((1,3),(2,4)) := by
  sorry

theorem three_leaf_multiplicity_at_least_two :
    2 ≤ (descriptors tree rotatedTree).card := by
  sorry

theorem quotient_mass (X : Type) [DecidableEq X] (U V : Finset X)
    (Q : X → X → ℝ) (forward backward : ℝ) (symm : ∀ x y, Q x y = Q y x)
    (rowU : ∀ x ∈ U, ∑ y ∈ V, Q x y = forward)
    (rowV : ∀ y ∈ V, ∑ x ∈ U, Q y x = backward) :
    (U.card : ℝ) * forward = V.card * backward := by
  sorry

theorem quotient_ratio (X : Type) [DecidableEq X] (U V : Finset X)
    (Q : X → X → ℝ) (forward backward sourceAut destAut : ℝ)
    (symm : ∀ x y, Q x y = Q y x)
    (rowU : ∀ x ∈ U, ∑ y ∈ V, Q x y = forward)
    (rowV : ∀ y ∈ V, ∑ x ∈ U, Q y x = backward)
    (orbit : (U.card : ℝ) * sourceAut = V.card * destAut)
    (nonempty : V.Nonempty) (hasForward : forward ≠ 0) (hasAut : sourceAut ≠ 0) :
    backward / forward = destAut / sourceAut := by
  sorry

end TailOneProposals
