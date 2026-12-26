module

public import AnnotatedWSP.Defs

@[expose] public section

set_option autoImplicit false

namespace AnnotatedWSP

open scoped BigOperators

theorem profile_opens_iff (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode ≠ some .profile ↔ row.lastOccupied i ≤ k := by
  sorry

theorem query_opens_iff (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode ≠ some .query ↔
      k < row.lastOccupied i ∨ (k = row.lastOccupied i ∧ mode = .diagonal) := by
  sorry

theorem profile_run_cost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ)
    (mode : Mode) (_hki : k ≤ i) :
    runCost rows k i j =
      ∑ t, rowScoreFrom (rows t) (List.replicate (i - k) .profile) k j
        (priorQueryEvent (rows t) k mode) := by
  sorry

theorem final_query_step_cost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ)
    (previous next : Mode) (hki : k ≤ i) :
    nextCost rows k i j previous next =
      ∑ t, rowScoreFrom (rows t) [if next = .diagonal then .diagonal else .query] i j
        (afterProfileRun (rows t) k i previous) := by
  sorry

theorem singleton_update_optimal {r : ℕ} (rows : Fin r → Row) (width queryLength : ℕ) :
    ∃ path : List Step, legalPath width queryLength path ∧
      optimum rows width queryLength = some (crossScore rows path) ∧
      ∀ alt, legalPath width queryLength alt → crossScore rows alt ≤ crossScore rows path := by
  sorry

theorem wsp_difference_eq_cross {n : ℕ} {α : Type} (score : PairScorer n α)
    (before after : Alignment n α) (q : Fin n) (hRetained : sameRetainedRows before after q) :
    wsp score after - wsp score before = crossWsp score after q - crossWsp score before q := by
  sorry

theorem fixed_alignments_finite {n : ℕ} {α : Type} (words : Fin n → List α) :
    {a : Alignment n α | preservesRows words a}.Finite := by
  sorry

theorem no_infinite_strict_refinement {n : ℕ} {α : Type} (words : Fin n → List α)
    (score : PairScorer n α) (steps : ℕ → Alignment n α)
    (hValid : ∀ t, preservesRows words (steps t)) :
    ¬ (∀ t, wsp score (steps t) < wsp score (steps (t + 1))) := by
  sorry

theorem stable_sweep_local_optimum {n : ℕ} {α : Type} (words : Fin n → List α)
    (score : PairScorer n α) (a : Alignment n α) (_hValid : preservesRows words a)
    (hSweep : ∀ q : Fin n, ∃ best : Alignment n α, preservesRows words best ∧
      sameRetainedRows a best q ∧ crossWsp score best q ≤ crossWsp score a q ∧
      ∀ alt, preservesRows words alt → sameRetainedRows a alt q →
        crossWsp score alt q ≤ crossWsp score best q) :
    ∀ q : Fin n, ∀ alt, preservesRows words alt → sameRetainedRows a alt q →
      wsp score alt ≤ wsp score a := by
  sorry

end AnnotatedWSP
