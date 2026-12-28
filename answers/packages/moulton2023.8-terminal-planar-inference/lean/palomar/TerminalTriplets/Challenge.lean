module

public import TerminalTriplets.Defs

public section

namespace TerminalTriplets

open scoped BigOperators

theorem outer_iff_nonbetweenness (p : Nat → Nat) (a b c : Nat) :
    Outer p (rooted a b c) ↔ ¬ Between p a c b := by
  sorry

theorem source_order_reduction (p : Nat → Nat) (a b c : Nat)
    (ab : p a ≠ p b) (bc : p b ≠ p c) (ac : p a ≠ p c) :
    (Outer p (rooted b c a) ∧ Outer p (rooted a b c)) ↔ Between p a b c := by
  sorry

theorem outgroup_charge (p : Nat → Nat) (a b c : Nat) :
    ¬ Outer p (rooted a b c) ↔ PrefixCut p a b c := by
  sorry

theorem interval_iff_permitted_triplets {X C : Taxa} {p : Nat → Nat}
    (inX : C ⊆ X) (order : Ordered X p) :
    Interval X C p ↔ ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ X, c ∉ C → Outer p (rooted a b c) := by
  sorry

theorem captured_monotone (T : Profile) (w : Triplet → Nat) {P Q : Triplet → Prop}
    (implies : ∀ t ∈ T, P t → Q t) : captured T w P ≤ captured T w Q := by
  sorry

theorem total_loss_by_outgroup {X : Taxa} {T : Profile}
    (data : WellFormed X T) (w : Triplet → Nat) (p : Nat → Nat) :
    (∑ c ∈ X, outgroupLoss T w p c) = captured T w (fun t => ¬ Outer p t) := by
  sorry

theorem weighted_order_threshold (X : Taxa) (T : Profile) (w : Triplet → Nat) (k : Nat)
    (boundary : ∀ N : Network, N.legal X → Terminal N X → ∃ p, Ordered X p ∧
      ∀ t ∈ T, N.displays t → Outer p t)
    (draw : ∀ p, Ordered X p → ∃ N : Network, N.legal X ∧ Terminal N X ∧
      ∀ t ∈ T, Outer p t → N.displays t) :
    (∃ N, N.legal X ∧ Terminal N X ∧ k ≤ captured T w N.displays) ↔
      ∃ p, Ordered X p ∧ k ≤ captured T w (Outer p) := by
  sorry

end TerminalTriplets
