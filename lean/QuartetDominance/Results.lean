module
public import QuartetDominance.Defs

public section
open scoped Classical
namespace QuartetDominance

/-- Theorem 1, with every labelled topology represented in the input. -/
theorem fullSupport (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Profile n, witness P ∧ ∀ t : Topology n, t ∈ P := by
  sorry

/-- Theorem 1, explicit upper bound counting all copies. -/
theorem polynomialProfile (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Profile n, witness P ∧ P.card ≤ 393216 * n ^ 17 := by
  sorry

/-- Lemma 3, equality of the three counts for each four-set. -/
theorem neutralProfile (n : ℕ) (hn : 5 ≤ n) (t : Topology n) :
    ∃ P : Profile n, t ∈ P ∧ P.card ≤ (2 * n) ^ 12 ∧
      ∀ (Q : Quad n) (j k : Fin 3), frequency P Q j = frequency P Q k := by
  sorry

/-- Theorem 4, integer score realization with bounded list size. -/
theorem realizeWeights (n : ℕ) (hn : 5 ≤ n) (w : Weights n) :
    ∃ (P : Profile n) (b : ℤ), realizes P w b ∧
      P.card ≤ 3 * (2 * n) ^ 12 * normOne w := by
  sorry

/-- Theorem 4, full-support realization. -/
theorem realizeFull (n : ℕ) (hn : 5 ≤ n) (w : Weights n) :
    ∃ (P : Profile n) (b : ℤ), realizes P w b ∧ ∀ t : Topology n, t ∈ P := by
  sorry

/-- Lemma 2. Positive and negative parts encode the signed multiset.
Zero mass and all local margins are explicit. -/
theorem isolate (n : ℕ) (hn : 5 ≤ n) (Q : Quad n) (j : Fin 3) :
    ∃ A B : Profile n, A.card = 3 ∧ B.card = 3 ∧
      ∀ (R : Quad n) (k : Fin 3), (frequency A R k : ℤ) - (frequency B R k : ℤ) =
        (if R = Q then (if k = j then 2 else -1) else 0) := by
  sorry

end QuartetDominance
