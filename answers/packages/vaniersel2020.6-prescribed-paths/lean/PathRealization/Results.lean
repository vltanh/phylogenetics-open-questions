module

public import PathRealization.Completion

@[expose] public section

namespace PathRealization

/-- Realization is equivalent to admissibility of the finite path-position quotient. -/
theorem partition_iff {n : ℕ} (hn : 2 ≤ n) (D : Demand n) : Realizable D ↔ Admissible D := by
  refine ⟨admissible_of_realizable hn D, ?_⟩
  intro h
  obtain ⟨m, _, H, net, fit⟩ := bounded_of_admissible hn D h
  exact ⟨m, H, net, fit⟩

/-- Every realizable demand matrix has a network with at most `n + 6 * positions D` vertices. -/
theorem bounded_realization {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Realizable D) :
    ∃ m, m ≤ n + 6 * positions D ∧ ∃ H : LabeledGraph n m, Network H ∧ Fits D H :=
  bounded_of_admissible hn D (admissible_of_realizable hn D hD)

end PathRealization
