import MaximumDefinedLCAs.Defs

open MaximumDefinedLCAs

namespace MaximumDefinedLCAsChallenge

theorem agreement_implies_admissible (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (S : Finset (Pair X)) (selected : I.requiredPairs ⊆ S)
    (N : Network X) (hN : N.valid) (agree : N.agrees I)
    (hUnique : ∀ p ∈ S, N.uniquePair p) : Admissible I S := by
  sorry

theorem omissions_hit_conflicts (X : Type) [Fintype X] [DecidableEq X]
    (I : Instance X) (D : Finset (Pair X))
    (_optional : D ⊆ I.optionalPairs) :
    Feasible I (I.optionalPairs \ D) ↔
      ∀ C, Conflict I C → ∃ p ∈ D, p ∈ C := by
  sorry

theorem reduction_forces_cover (m : ℕ) (E : Edges m) (ordered : ∀ e ∈ E, e.1 < e.2)
    (anchored : Bool) (N : Network (GadgetLeaf m))
    (hN : N.valid) (agree : N.agrees (reduction E anchored)) :
    ∃ C : Finset (Fin m), Covers E C ∧
      ∀ i, (i ∈ C ↔ pair GadgetLeaf.x (.v i) ∈ N.ambiguous) := by
  sorry

theorem network_budget_implies_cover (m : ℕ) (E : Edges m)
    (ordered : ∀ e ∈ E, e.1 < e.2) (anchored : Bool) (k : ℕ)
    (witness : ∃ N : Network (GadgetLeaf m), N.valid ∧ N.agrees (reduction E anchored) ∧
      N.ambiguous.card ≤ k) :
    ∃ C : Finset (Fin m), Covers E C ∧ C.card ≤ k := by
  sorry

end MaximumDefinedLCAsChallenge
