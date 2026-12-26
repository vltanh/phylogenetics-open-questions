import GreedyTrace.Main

namespace GreedyTraceChallenge

open GreedyTrace

theorem score_bound {n : ℕ} (A : Alignment n) :
    score A ≤ max (2 * n + 4) 8 := by
  exact GreedyTrace.score_bound A

theorem good_score (n : ℕ) : score (goodAlignment n) = 2 * n + 4 := by
  exact GreedyTrace.good_score n

theorem bad_score (n : ℕ) : score (badAlignment n) = 8 := by
  exact GreedyTrace.bad_score n

theorem exact_optimum (n : ℕ) :
    IsGreatest (Set.range (@score n)) (max (2 * n + 4) 8) := by
  exact GreedyTrace.exact_optimum n

theorem greedy_before {n i : ℕ} (hi : i < n) (C : Finset Row) :
    GreedyStep n ⟨i, 0, 0⟩ C ↔ C = {Row.x} := by
  exact GreedyTrace.greedy_before hi C

theorem greedy_corner (n : ℕ) (C : Finset Row) :
    GreedyStep n ⟨n, 0, 0⟩ C ↔ C = {Row.x, Row.z} := by
  exact GreedyTrace.greedy_corner n C

theorem greedy_middle (n : ℕ) (C : Finset Row) :
    GreedyStep n ⟨n + 1, 0, 1⟩ C ↔ C = {Row.y, Row.z} := by
  exact GreedyTrace.greedy_middle n C

theorem greedy_tail {n j : ℕ} (C : Finset Row) :
    GreedyStep n ⟨n + 1, j, 2⟩ C ↔ j < n + 1 ∧ C = {Row.y} := by
  exact GreedyTrace.greedy_tail C

theorem every_greedy_run {n v : ℕ} (h : GreedyRun n ⟨0, 0, 0⟩ v) : v = 8 := by
  exact GreedyTrace.every_greedy_run h

theorem exists_greedy_run (n : ℕ) : GreedyRun n ⟨0, 0, 0⟩ 8 := by
  exact GreedyTrace.exists_greedy_run n

theorem no_constant_factor (K : ℕ) :
    ∃ n : ℕ, GreedyRun n ⟨0, 0, 0⟩ 8 ∧
      K * 8 < score (goodAlignment n) := by
  exact GreedyTrace.no_constant_factor K

theorem no_real_factor (c : ℝ) :
    ∃ n : ℕ, GreedyRun n ⟨0, 0, 0⟩ 8 ∧
      ∀ v : ℕ, GreedyRun n ⟨0, 0, 0⟩ v →
        c * (v : ℝ) < (score (goodAlignment n) : ℝ) := by
  exact GreedyTrace.no_real_factor c

end GreedyTraceChallenge
