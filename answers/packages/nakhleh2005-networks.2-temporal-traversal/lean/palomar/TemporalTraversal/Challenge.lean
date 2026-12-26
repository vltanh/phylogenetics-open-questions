import TemporalTraversal.Defs

set_option autoImplicit false

namespace TemporalTraversalChallenge

open TemporalTraversal

/-- Privacy persists and each event removes one active lineage. -/
theorem step_private {X : Type} [DecidableEq X] (A B : Family X) (e : Event)
    (hA : Private A) (h : Step e A B) :
    Private B ∧ A.card = B.card + 1 := by
  sorry

/-- Lemma 1, any feasible first choices are connected by two-step diamonds. -/
theorem first_step_connected {X : Type} [DecidableEq X]
    (A B C : Family X) (k : ℕ) (hA : Private A)
    (hB : FirstChoice A k B) (hC : FirstChoice A k C) :
    Relation.ReflTransGen (FirstLink A k) B C := by
  sorry

/-- Theorem 2, fixed-tier connectivity from an arbitrary private family. -/
theorem fixed_tier_connected {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A k d) :
    Relation.ReflTransGen (TierMove A k) c d := by
  sorry

/-- Theorem 3, a target-directed acyclic next-move rule. Complexity remains in the paper. -/
theorem convergent_route {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (target : List (Family X))
    (hA : Private A) (ht : InTier A k target) :
    ∃ parent : List (Family X) → Option (List (Family X)),
      parent target = none ∧
      (∀ c, InTier A k c → c ≠ target →
        ∃ d, parent c = some d ∧ TierMove A k c d) ∧
      (∀ c, InTier A k c →
        ∃ m : ℕ, (fun x => (parent x).getD x)^[m] c = target) := by
  sorry

/-- Theorem 4, the interior of a tree-then-reticulation pair is forced by the endpoints. -/
theorem tree_reticulation_boundary {X : Type} [DecidableEq X] (A B B' C : Family X)
    (hA : Private A) (h₁ : Step .tree A B) (h₂ : Step .reticulation B C)
    (h₁' : Step .tree A B') (h₂' : Step .reticulation B' C) :
    B = B' := by
  sorry

/-- Theorem 4, four-label profile components are exactly the six first pairs. -/
theorem four_label_profile_components
    (c d : List (Family (Fin 4)))
    (hc : Completed singletonFamily [.tree, .reticulation, .tree] c)
    (hd : Completed singletonFamily [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove singletonFamily [.tree, .reticulation, .tree]) c d ↔
      c.tail.head? = d.tail.head? := by
  sorry

end TemporalTraversalChallenge
