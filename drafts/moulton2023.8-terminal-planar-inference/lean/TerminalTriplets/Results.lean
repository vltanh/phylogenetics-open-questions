module
public import TerminalTriplets.Defs
public section
namespace TerminalTriplets

theorem one_universal_for_order (X : Taxa) (p : Nat → Nat) (hn : X.Nonempty)
    (ho : Ordered X p) :
    ∃ N, N.legal X ∧ Terminal N X ∧ N.vertices.card ≤ 2 * X.card * X.card ∧
      ∀ C, FullTree X C → (ShowsTree N X C ↔ ∀ A ∈ C, Interval X A p) := by
  sorry

theorem compatible_triplets (X : Taxa) (T : Profile) (hn : X.Nonempty)
    (h : WellFormed X T) :
    (∃ N, N.legal X ∧ Terminal N X ∧ ∀ t ∈ T, N.displays t) ↔
      ∃ p, Ordered X p ∧ ∀ t ∈ T, Outer p t := by
  sorry

theorem complete_tree_input (X : Taxa) (S : Finset (Finset Taxa)) (hn : X.Nonempty)
    (h : ∀ C ∈ S, FullTree X C) :
    (∃ N, N.legal X ∧ Terminal N X ∧ ∀ C ∈ S, ShowsTree N X C) ↔
      ∃ p, Ordered X p ∧ ∀ C ∈ S, ∀ A ∈ C, Interval X A p := by
  sorry

theorem best_weight (X : Taxa) (T : Profile) (w : Triplet → Nat)
    (hn : X.Nonempty) (h : WellFormed X T) (k : Nat) :
    (∃ N, N.legal X ∧ Terminal N X ∧ k ≤ captured T w N.displays) ↔
      ∃ p, Ordered X p ∧ k ≤ captured T w (Outer p) := by
  sorry

end TerminalTriplets
