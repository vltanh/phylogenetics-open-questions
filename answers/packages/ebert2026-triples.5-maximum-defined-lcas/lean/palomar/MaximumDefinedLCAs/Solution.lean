import MaximumDefinedLCAs.Defs

set_option autoImplicit false

open scoped BigOperators

namespace MaximumDefinedLCAsChallenge

open MaximumDefinedLCAs

/-- Least-preorder success constructs a network with exactly the chosen unique pairs. -/
theorem preorder_characterization (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (valid : I.valid) (S : Finset (Pair X))
    (selected : I.requiredPairs ⊆ S) (pairs : S ⊆ leafPairs X) :
    Admissible I S ↔
      ∃ N : Network X, N.valid ∧ N.agrees I ∧ N.ambiguous = leafPairs X \ S := by
  sorry

/-- Any agreement can preserve all the original unique pairs and add the mandatory ones. -/
theorem normalize_omissions (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (valid : I.valid)
    (N : Network X) (hN : N.valid) (agree : N.agrees I) :
    ∃ M : Network X, M.valid ∧ M.agrees I ∧
      M.ambiguous ⊆ N.ambiguous ∩ I.optionalPairs := by
  sorry

theorem omissions_hit_conflicts (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (I : Instance X) (valid : I.valid) (D : Finset (Pair X))
    (optional : D ⊆ I.optionalPairs) :
    Feasible I (I.optionalPairs \ D) ↔
      ∀ C, Conflict I C → ∃ p ∈ D, p ∈ C := by
  sorry

/-- A network agreeing with the graph gadget induces a cover on optional pairs. -/
theorem reduction_forces_cover (m : ℕ) (E : Edges m) (ordered : ∀ e ∈ E, e.1 < e.2)
    (anchored : Bool) (N : Network (GadgetLeaf m))
    (hN : N.valid) (agree : N.agrees (reduction E anchored)) :
    ∃ C : Finset (Fin m), Covers E C ∧
      ∀ i, (i ∈ C ↔ pair GadgetLeaf.x (.v i) ∈ N.ambiguous) := by
  sorry

/-- The spine construction realizes precisely the omitted pairs of a cover. -/
theorem cover_gives_agreement (m : ℕ) (E : Edges m) (ordered : ∀ e ∈ E, e.1 < e.2)
    (anchored : Bool) (C : Finset (Fin m)) (cover : Covers E C) :
    ∃ N : Network (GadgetLeaf m), N.valid ∧ N.agrees (reduction E anchored) ∧
      N.ambiguous = C.image (fun i => pair GadgetLeaf.x (.v i)) := by
  sorry

/-- The threshold and optimum are preserved by the reduction. -/
theorem reduction_preserves_budget (m : ℕ) (E : Edges m)
    (ordered : ∀ e ∈ E, e.1 < e.2) (anchored : Bool) (k : ℕ) :
    (∃ N : Network (GadgetLeaf m), N.valid ∧ N.agrees (reduction E anchored) ∧
      N.ambiguous.card ≤ k) ↔
    (∃ C : Finset (Fin m), Covers E C ∧ C.card ≤ k) := by
  sorry

end MaximumDefinedLCAsChallenge
