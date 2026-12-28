import HistoryPruning.Incumbent

open scoped BigOperators

/-! Exact copies of the Challenge targets, proved by the substantive library.
This file does not import the Challenge. -/

namespace HistoryPruningChallenge

open HistoryPruning

theorem staged_projection {n : ℕ} (p r : Rank n) (i j : Fin n) :
    placementProjection (stagedPlacement p r) i j =
      stage (rankMatrix p i j) ++ stage (rankMatrix r i j) := by
  exact HistoryPruning.staged_projection p r i j

theorem completed_history_realization {n : ℕ} (p r : History n) :
    ∃ a : Placement n, ∀ g e s : ℚ,
      placementScore g e s a = completionCost g e s p.val r.val := by
  exact HistoryPruning.completed_history_realization p r

theorem prefix_formula {n : ℕ} (g e δ : ℚ) (p : History n) :
    prefixCost g e (2 * (g + e) - δ) p =
      2 * (g + e) * pairCount n - δ * tieCount p := by
  exact HistoryPruning.prefix_formula g e δ p

theorem sync_completion {n : ℕ} (g e s : ℚ) (p : History n) :
    completionCost g e s p.val (tiedMatrix n) = prefixCost g e s p := by
  exact HistoryPruning.sync_completion g e s p

theorem exposure_identity {n : ℕ} (g e δ : ℚ) (p q : History n) :
    completionCost g e (2 * (g + e) - δ) q.val (reverseMatrix p.val) -
      completionCost g e (2 * (g + e) - δ) p.val (reverseMatrix p.val) =
      (g - δ) * mergeCount p q + δ * splitCount p q + g * reversalCount p q := by
  exact HistoryPruning.exposure_identity g e δ p q

theorem every_history_exposed {n : ℕ} (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (p q : History n) (hne : p ≠ q) :
    completionCost g e (2 * (g + e) - δ) p.val (reverseMatrix p.val) <
      completionCost g e (2 * (g + e) - δ) q.val (reverseMatrix p.val) := by
  exact HistoryPruning.every_history_exposed g e δ hδ hg p q hne

theorem no_dominance {n : ℕ} (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (p q : History n) (hne : p ≠ q) :
    ¬ Dominates g e (2 * (g + e) - δ) q p := by
  exact HistoryPruning.no_dominance g e δ hδ hg p q hne

theorem history_count_bounds (n : ℕ) :
    n.factorial ≤ Fintype.card (History n) ∧
      Fintype.card (History n) ≤ n ^ n := by
  exact HistoryPruning.history_count_bounds n

theorem exact_optimum (n : ℕ) (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e)) :
    IsLeast {v : ℚ | ∃ a : List (Finset (Fin n)),
      ValidAlignment a ∧ alignmentScore g e s a = v} (s * pairCount n) := by
  exact HistoryPruning.exact_optimum n g e s hg he hs hsmax

theorem exact_placement_optimum (n : ℕ) (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e)) :
    IsLeast {v : ℚ | ∃ a : Placement n, placementScore g e s a = v}
      (s * pairCount n) := by
  exact HistoryPruning.exact_placement_optimum n g e s hg he hs hsmax

theorem twice_pairCount (n : ℕ) :
    2 * pairCount n = (n : ℚ) * ((n : ℚ) - 1) := by
  exact HistoryPruning.twice_pairCount n

theorem incumbent_score (n : ℕ) (g e s : ℚ) :
    placementScore g e s (incumbentPlacement n) = incumbentValue n g e := by
  exact HistoryPruning.incumbent_score n g e s

theorem all_survive_feasible_incumbent (n : ℕ) (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (he : 0 ≤ e) :
    (∃ a : Placement (n + 2),
      placementScore g e (2 * (g + e) - δ) a = incumbentValue n g e) ∧
    (∀ p : History (n + 2),
      ¬ BoundPrunable g e (2 * (g + e) - δ) (incumbentValue n g e) p) ∧
    (∀ p q : History (n + 2), p ≠ q →
      ¬ Dominates g e (2 * (g + e) - δ) q p) := by
  exact HistoryPruning.all_survive_feasible_incumbent n g e δ hδ hg he

theorem near_parameters (n : ℕ) : 0 < nearDelta n ∧ nearDelta n < 1 := by
  exact HistoryPruning.near_parameters n

theorem near_optimum (n : ℕ) :
    IsLeast {v : ℚ | ∃ a : Placement (n + 2),
      placementScore 1 1 (4 - nearDelta n) a = v} (nearOptimum n) := by
  exact HistoryPruning.near_optimum n

theorem near_ratio (n : ℕ) :
    incumbentValue n 1 1 / nearOptimum n = 1 + 7 / (4 * (n + 2 : ℚ) - 1) := by
  exact HistoryPruning.near_ratio n

end HistoryPruningChallenge
