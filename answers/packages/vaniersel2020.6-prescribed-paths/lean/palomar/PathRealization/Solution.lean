module

public import PathRealization.Results

public section

namespace PathRealizationChallenge

open PathRealization

theorem admissible_core_structure {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Admissible D) :
    ∃ m, m ≤ n + positions D ∧ ∃ H : LabeledGraph n m,
      H.graph.Preconnected ∧ Fits D H ∧ (∀ x, degree H.graph (H.leaf x) = 1) ∧
        ∀ v, (∀ x, H.leaf x ≠ v) → degree H.graph v = 2 ∨ degree H.graph v = 3 :=
  PathRealization.admissible_core_structure hn D hD

theorem bounded_of_admissible {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Admissible D) :
    ∃ m, m ≤ n + 6 * positions D ∧ ∃ H : LabeledGraph n m, Network H ∧ Fits D H :=
  PathRealization.bounded_of_admissible hn D hD

theorem partition_iff {n : ℕ} (hn : 2 ≤ n) (D : Demand n) : Realizable D ↔ Admissible D :=
  PathRealization.partition_iff hn D

theorem bounded_realization {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Realizable D) :
    ∃ m, m ≤ n + 6 * positions D ∧ ∃ H : LabeledGraph n m, Network H ∧ Fits D H :=
  PathRealization.bounded_realization hn D hD

end PathRealizationChallenge
