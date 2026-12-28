module
public import TreeNet.Bounds
public import TreeNet.Ancestry
/-! Counts of the source's TreeNet-reconciliation maps on a fixed host DAG. -/
@[expose] public section
namespace TreeNetChallenge
open TreeNet TreeNet.Gene
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Every cell counts the full reconciliations of this gene subtree at a specified host
location. The finite map predicate uses literal separated routes and all ancestor pairs. -/
theorem conditioned_count (N : Network V E) (T : Gene V) (p : Location V E) :
    table N T p = Nat.card {f : Maps E T // Literal N T f ∧ root f = p} := by
  rw [table_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f => and_congr_left (fun _ => valid_iff_literal N T f)))

/-- The sum of the table at the root counts the distinct maps, regardless of how many
separated route pairs witness the events of any one map. -/
theorem exact_count (N : Network V E) (T : Gene V) :
    (∑ p, table N T p) = Nat.card {f : Maps E T // Literal N T f} := by
  rw [count_maps]
  exact Nat.card_congr (Equiv.subtypeEquivRight (valid_iff_literal N T))

/-- Decision for arbitrary arity and arbitrary host reticulation. -/
theorem recognizes (N : Network V E) (T : Gene V) :
    (0 < ∑ p, table N T p) ↔ ∃ f : Maps E T, Literal N T f := by
  rw [decision_iff]
  exact exists_congr (valid_iff_literal N T)

/-- The number of maps is bounded by the number of all assignments of a
location to every gene-tree vertex, giving a polynomial bound on its bit length. -/
theorem assignment_bound (N : Network V E) (T : Gene V) :
    (∑ p, table N T p) ≤ (Fintype.card V + Fintype.card E) ^ size T := by
  exact answer_bound N T

end TreeNetChallenge
