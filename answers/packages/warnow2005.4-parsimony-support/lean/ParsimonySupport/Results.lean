module

public import ParsimonySupport.Defs

@[expose] public section

namespace ParsimonySupport

/-- Fitch computes the minimum of the ancestral-state costs. -/
theorem fitch_is_ancestral_min {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (x : Refinement T) :
    (score T c x : WithTop ℕ) =
      Finset.univ.inf (ancestralCost c (expanded T x)) := by
  sorry

/-- Lemma 1. The result of the directed recurrence is attained. -/
theorem reachable_iff {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (v u : Fin n) (h : u ∈ T.ports v) (A : Finset (Fin r)) :
    A ∈ reachable T c n v u ↔
      ∃ x : Refinement T, (fit c (branch T x n v u)).states = A := by
  sorry

/-- Lemma 1. All ports at a vertex can be realized together. -/
theorem reachable_together {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (v : Fin n) (input : Fin n → Finset (Fin r))
    (h : ∀ u ∈ T.ports v, input u ∈ reachable T c n u v) :
    ∃ x : Refinement T, ∀ u ∈ T.ports v, (fit c (branch T x n u v)).states = input u := by
  sorry

/-- Theorem 2. The local test recovers the exact support. -/
theorem localSupport_eq_support {n r : ℕ} (T : Scaffold n) (c : Character n r) :
    localSupport T c = support T c := by
  sorry

/-- Theorem 3. The factor sum is the actual common-tree score. -/
theorem factorization {n r k : ℕ} (T : Scaffold n) (c : Fin k → Character n r)
    (baseline x : Refinement T) :
    (∑ j, factor T (c j) baseline x) = ∑ j, score T (c j) x := by
  sorry

/-- Theorem 3. A minimizer of the factors is a minimizer of the actual score. -/
theorem factor_minimizer {n r k : ℕ} (T : Scaffold n) (c : Fin k → Character n r)
    (baseline x : Refinement T)
    (best : ∀ y : Refinement T,
      (∑ j, factor T (c j) baseline x) ≤ ∑ j, factor T (c j) baseline y) :
    ∀ y : Refinement T, (∑ j, score T (c j) x) ≤ ∑ j, score T (c j) y := by
  intro y
  rw [← factorization T c baseline x, ← factorization T c baseline y]
  exact best y

/-- Theorem 3. One elimination step attains the reduced objective. -/
theorem eliminate_one {n : ℕ} (v : Fin n) (choices : Finset ℕ) (h : choices.Nonempty)
    (scoreRest scoreBucket : (Fin n → ℕ) → ℕ) (x : Fin n → ℕ)
    (independent : ∀ a, scoreRest (update n x v a) = scoreRest x) :
    ∃ best ∈ choices,
      ∀ a ∈ choices, scoreRest x + scoreBucket (update n x v best) ≤
        scoreRest (update n x v a) + scoreBucket (update n x v a) := by
  sorry

end ParsimonySupport
