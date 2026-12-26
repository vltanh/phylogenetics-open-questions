module

public import SandwichUniqueness.Prune

@[expose] public section

namespace SandwichUniqueness

/-- The graph application uses the literal forbidden-induced-P4 predicate. -/
theorem cograph_core_iff_unique_minimal (n : ℕ) (L U : Finset (Edge n))
    (hLU : L ⊆ U) :
    Cograph (core Cograph L U) ↔ ∃! H, Minimal Cograph L U H :=
  core_property_iff_unique_minimal Cograph L U hLU

theorem cograph_classification_unique (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n)) :
    classify Cograph oracle L U = .uniqueMinimal ↔
      ∃! H, Minimal Cograph L U H :=
  classification_unique_iff Cograph oracle ho L U

theorem cograph_minimalOutput_correct (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n))
    (hs : HasSolution Cograph L U) :
    Minimal Cograph L U (minimalOutput oracle L U) :=
  minimalOutput_correct Cograph oracle ho L U hs

theorem cograph_second_minimal_output (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n))
    (hs : HasSolution Cograph L U) (hbad : ¬ Cograph (core Cograph L U)) :
    ∃ e, e ∈ minimalOutput oracle L U ∧ e ∉ core Cograph L U ∧
      Minimal Cograph L U (minimalOutput oracle L (U.erase e)) ∧
      e ∉ minimalOutput oracle L (U.erase e) ∧
      minimalOutput oracle L (U.erase e) ≠ minimalOutput oracle L U :=
  second_minimal_output Cograph oracle ho L U hs hbad

theorem optional_edges_quadratic (n : ℕ) (L U : Finset (Edge n)) :
    (U \ L).card ≤ n * n := by
  calc
    (U \ L).card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ Fintype.card (Edge n) := Finset.card_le_univ U
    _ = n * n := by simp [Edge]

theorem cograph_query_bound (n : ℕ) (L U : Finset (Edge n)) :
    (coreQueries L U).length ≤ n * n + 1 := by
  rw [core_query_count]
  exact Nat.add_le_add_right (optional_edges_quadratic n L U) 1

end SandwichUniqueness
