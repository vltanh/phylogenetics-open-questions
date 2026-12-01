module
public import QuartetDominance.Results
public section
open scoped Classical
namespace QuartetDominanceChallenge
open QuartetDominance

/-- Theorem 1, full support and unique optimum with middle rank everywhere. -/
theorem fullSupport (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Profile n, witness P ∧ ∀ t : Topology n, t ∈ P := by
  exact QuartetDominance.fullSupport n hn

/-- Theorem 1, polynomial profile size. -/
theorem polynomialProfile (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Profile n, witness P ∧ P.card ≤ 393216 * n ^ 17 := by
  exact QuartetDominance.polynomialProfile n hn

/-- Lemma 3, affine balancing multiset through any prescribed tree. -/
theorem neutralProfile (n : ℕ) (hn : 5 ≤ n) (t : Topology n) :
    ∃ P : Profile n, t ∈ P ∧ P.card ≤ (2 * n) ^ 12 ∧
      ∀ (Q : Quad n) (j k : Fin 3), frequency P Q j = frequency P Q k := by
  exact QuartetDominance.neutralProfile n hn t

/-- Theorem 4, local margins and explicit profile size. -/
theorem realizeWeights (n : ℕ) (hn : 5 ≤ n) (w : Weights n) :
    ∃ (P : Profile n) (b : ℤ), realizes P w b ∧
      P.card ≤ 3 * (2 * n) ^ 12 * normOne w := by
  exact QuartetDominance.realizeWeights n hn w

/-- Theorem 4, full support with prescribed score differences. -/
theorem realizeFull (n : ℕ) (hn : 5 ≤ n) (w : Weights n) :
    ∃ (P : Profile n) (b : ℤ), realizes P w b ∧ ∀ t : Topology n, t ∈ P := by
  exact QuartetDominance.realizeFull n hn w

/-- Lemma 2, signed quartet isolation. -/
theorem isolate (n : ℕ) (hn : 5 ≤ n) (Q : Quad n) (j : Fin 3) :
    ∃ A B : Profile n, A.card = 3 ∧ B.card = 3 ∧
      ∀ (R : Quad n) (k : Fin 3), (frequency A R k : ℤ) - (frequency B R k : ℤ) =
        (if R = Q then (if k = j then 2 else -1) else 0) := by
  exact QuartetDominance.isolate n hn Q j

end QuartetDominanceChallenge
