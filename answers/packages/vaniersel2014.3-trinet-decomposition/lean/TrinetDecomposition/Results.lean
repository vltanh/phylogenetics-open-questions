import TrinetDecomposition.Defs

namespace TrinetDecomposition

variable {V L : Type} [DecidableEq V] [DecidableEq L]

theorem restriction_transitive (N P R : Network V L) (Y Z : Finset L)
    (binary : Binary N) (hY : Restriction N Y P) (hZ : Restriction P Z R) :
    Restriction N Z R := by
  sorry

theorem shortest_trace (N : Network V L) (T : TrinetTable V L) (C : Finset L)
    (binary : Binary N) (recoverable : Recoverable N) (complete : InducedTable N T)
    (size : 3 ≤ N.labels.card) (proper : C ∈ hierarchy N ∧ C ≠ N.labels) :
    ∃ Y M (observed : List (Network V Unit)),
      Y ⊆ N.labels ∧ Y.card = 3 ∧ (Y ∩ C).card = min 2 C.card ∧ T Y = some M ∧
      CorrectUnary M (Y ∩ C) observed ∧ CorrectUnary N C observed ∧
      ∀ Z Q (other : List (Network V Unit)), Z ⊆ N.labels → Z.card = 3 →
        (Z ∩ C).card = min 2 C.card → T Z = some Q → CorrectUnary Q (Z ∩ C) other →
        observed.length ≤ other.length ∧
          (other.length ≤ observed.length → CorrectUnary N C other) := by
  sorry

theorem recover_decomposition :
    ∃ recover : Finset L → TrinetTable V L → Decomposition V L,
      ∀ N T, Binary N → Recoverable N → 3 ≤ N.labels.card → InducedTable N T →
        Correct N (recover N.labels T) := by
  sorry

end TrinetDecomposition
