module

public import TripletBudget.Defs

@[expose] public section

namespace TripletBudgetChallenge

open TripletBudget
open scoped BigOperators

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Lemma 1, the root bipartitions are precisely the bipartitions of components. -/
theorem feasible_root_split (R : Set (Outcome α)) (hR : (candidates R).Nonempty)
    (A D : Finset α) (hA : A.Nonempty) (hD : D.Nonempty)
    (hdisj : Disjoint A D) (hcover : A ∪ D = Finset.univ) :
    (∃ T ∈ candidates R, rootSplit T = {A, D}) ↔
      (∀ C ∈ ahoComponents R Finset.univ, C ⊆ A ∨ C ⊆ D) := by
  sorry

/-- Theorem 2, the exact further query count for the root split. -/
theorem root_split_budget (R : Set (Outcome α)) (hR : (candidates R).Nonempty)
    (hn : 2 ≤ Fintype.card α) (budget : ℕ) :
    solvable rootSplit (candidates R) budget ↔
      (ahoComponents R (Finset.univ : Finset α)).card - 2 ≤ budget := by
  sorry

/-- Theorem 3, one strategy meets the component bound simultaneously on every tree. -/
theorem root_first_budget (R : Set (Outcome α)) (hR : (candidates R).Nonempty) :
    solvableWithin id (candidates R) (rootFirstBound R) (Fintype.card α ^ 2) := by
  sorry

/-- Lemma 4, compatible trees factor as the resolutions at the backbone vertices. -/
theorem compatible_factorization (R : Set (Outcome α)) (hR : (candidates R).Nonempty)
    (B : TripletBudget.Tree α) (hB : allRefine R B) :
    ∃ e : (↥(candidates R)) ≃
        ((V : ↥(internals B)) → ↥(candidates (localOutcomes R B V.val))),
      ∀ T V, (↑((e T V).val.clades) : Set (Finset ↥(children B V.val))) =
        projectClades T.val B V.val := by
  sorry

/-- Theorem 5, the full minimax depth is the sum of local depths for a forced backbone. -/
theorem backbone_budget (R : Set (Outcome α)) (hR : (candidates R).Nonempty)
    (B : TripletBudget.Tree α) (hB : allRefine R B) :
    optimalDepth R = localBudgetSum R B := by
  sorry

/-- The strict consensus used in the factorization is a hierarchy on the full taxon set. -/
theorem strict_consensus_exists (R : Set (Outcome α)) (hR : (candidates R).Nonempty) :
    ∃ B, forcedBackbone R B := by
  sorry

/-- Theorem 6, exact optimum at maximum strict-consensus outdegree three. -/
theorem ternary_budget (R : Set (Outcome α)) (hR : (candidates R).Nonempty)
    (B : TripletBudget.Tree α) (hB : forcedBackbone R B)
    (hdeg : ∀ C ∈ internals B, (children B C).card ≤ 3) :
    optimalDepth R =
      ((internals B).filter fun C => (children B C).card = 3).card := by
  sorry

/-- The single-step local depth recurrence used by Theorem 6. -/
theorem local_depth_recurrence (R : Set (Outcome α)) (hR : (candidates R).Nonempty)
    (depth : ℕ) :
    optimalDepth R ≤ depth + 1 ↔
      fixedOutput id (candidates R) ∨
        (∃ q : Finset α, q.card = 3 ∧ ∀ o : Outcome α, o.labels = q →
          (candidates (insert o R)).Nonempty → optimalDepth (insert o R) ≤ depth) := by
  sorry

/-- The local decision table in Theorem 6 has one four-way state per taxon triple. -/
theorem local_state_count (d : ℕ) :
    Fintype.card (Fin (d.choose 3) → Option (Fin 3)) =
      4 ^ d.choose 3 := by
  sorry

end TripletBudgetChallenge
