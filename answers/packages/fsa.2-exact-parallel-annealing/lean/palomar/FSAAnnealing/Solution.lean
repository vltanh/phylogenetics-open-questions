import FSAAnnealing.Model

open scoped BigOperators

namespace FSAAnnealingDraft
open FSAAnnealing

theorem interaction_detects_cycles {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (contracted : Set W) (hDag : Acyclic arc)
    (hq : ∀ x y, q x = q y → x = y ∨ q x ∈ contracted) :
    Acyclic (quotientRel arc q) ↔ Acyclic (interactionRel arc q contracted) := by
  sorry

theorem interaction_subset {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (small large : Set W) (hsub : small ⊆ large)
    (hDag : Acyclic (interactionRel arc q large)) :
    Acyclic (interactionRel arc q small) := by
  sorry

theorem subset_contractions_legal {R : Type*} [Fintype R] [DecidableEq R]
    (inst : Instance R) (p : Partition R) (batch small : List (Move R))
    (hp : Good inst p) (hcert : Certified inst p batch)
    (hsub : List.Sublist small batch) :
    Good inst (contract p small) := by
  sorry

theorem projects_precedence {V W : Type*} (arc : V → V → Prop)
    (q : V → W) {x y : V} (hxy : Relation.TransGen arc x y) :
    Relation.TransGen (quotientRel arc q) (q x) (q y) := by
  sorry

theorem aggregate_priority_upper {I : Type*} (parts : Finset I)
    (n d : I → ℝ) (bound : Value)
    (hd : ∀ i ∈ parts, 0 ≤ d i)
    (hz : ∀ i ∈ parts, d i = 0 → 0 ≤ n i)
    (hb : ∀ i ∈ parts, quotientPriority (n i) (d i) ≤ bound) :
    quotientPriority (∑ i ∈ parts, n i) (∑ i ∈ parts, d i) ≤ bound := by
  sorry

theorem exact_greedy_prefix {R : Type*} [Fintype R] [DecidableEq R]
    (inst : Instance R) (p : Partition R) (batch : List (Move R))
    (hweights : WellWeighted inst) (hp : Good inst p)
    (hcert : Certified inst p batch) :
    trace inst p batch := by
  sorry

theorem simultaneous_contract_agrees {R : Type*} [Fintype R] [DecidableEq R]
    (inst : Instance R) (p : Partition R) (batch : List (Move R))
    (hcert : Certified inst p batch) :
    (batch.foldl (fun current e => contract current [e]) p) = contract p batch := by
  sorry

end FSAAnnealingDraft
