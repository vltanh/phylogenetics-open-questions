import HistoryPruning.Counting

open scoped BigOperators

namespace HistoryPruning


theorem synchronous_placement_score (n : ℕ) (g e s : ℚ) :
    placementScore g e s (synchronousPlacement n) = s * pairCount n := by
  simp [placementScore, placementProjection, synchronousPlacement, familyScore,
    mergeTimes, score, pairCount, nsmul_eq_mul, mul_comm]

theorem exact_placement_optimum (n : ℕ) (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e)) :
    IsLeast {v : ℚ | ∃ a : Placement n, placementScore g e s a = v}
      (s * pairCount n) := by
  constructor
  · exact ⟨synchronousPlacement n, synchronous_placement_score n g e s⟩
  · intro v hv
    obtain ⟨a, rfl⟩ := hv
    exact family_lower_bound g e s hg he hs hsmax _ (placement_valid a)

/-- Emit every private letter separately, in row order. Then emit the common
letter of the last row, followed by all other common letters together. -/



theorem incumbent_pair (n : ℕ) (g e s : ℚ) (i j : Fin (n + 2)) (hij : i < j) :
    pairFull g e s (rankMatrix (fun k => k) i j)
      (rankMatrix (incumbentRank n) i j) =
      2 * (g + e) + (g + 2 * e) * indicator (j = Fin.last (n + 1)) := by
  have hi : i ≠ Fin.last (n + 1) := by
    intro heq
    subst i
    have hj := j.isLt
    change n + 1 < j.val at hij
    omega
  have hv : i.val < j.val := hij
  by_cases hj : j = Fin.last (n + 1)
  · have hil : i.val ≤ n := by
      rw [hj, Fin.val_last] at hv
      omega
    simp [rankMatrix, cmp, hv, hil, incumbentRank, hi, hj, indicator,
      pairFull, stage, score] <;> ring
  · simp [rankMatrix, cmp, hv, incumbentRank, hi, hj, indicator,
      pairFull, stage, score] <;> ring

theorem incumbent_score (n : ℕ) (g e s : ℚ) :
    placementScore g e s (incumbentPlacement n) = incumbentValue n g e := by
  rw [incumbentPlacement, staged_score]
  unfold completionCost
  have hp : ∀ ij ∈ rowPairs (n + 2),
      pairFull g e s (rankMatrix (fun k => k) ij.1 ij.2)
        (rankMatrix (incumbentRank n) ij.1 ij.2) =
        2 * (g + e) + (g + 2 * e) * indicator (ij.2 = Fin.last (n + 1)) := by
    intro ij hij
    exact incumbent_pair n g e s ij.1 ij.2 (Finset.mem_filter.mp hij).2
  rw [Finset.sum_congr rfl hp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [last_pair_count (n + 1)]
  simp only [incumbentValue, pairCount, Nat.cast_add, Nat.cast_one]
  ring

theorem incumbent_slack (n : ℕ) (g e : ℚ) (hg : 0 < g) (he : 0 ≤ e) :
    2 * (g + e) * pairCount (n + 2) < incumbentValue n g e := by
  have hn : (0 : ℚ) < n + 1 := by positivity
  have h : 0 < (g + 2 * e) * (n + 1) := mul_pos (by linarith) hn
  unfold incumbentValue
  linarith

theorem all_survive_feasible_incumbent (n : ℕ) (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (he : 0 ≤ e) :
    (∃ a : Placement (n + 2),
      placementScore g e (2 * (g + e) - δ) a = incumbentValue n g e) ∧
    (∀ p : History (n + 2),
      ¬ BoundPrunable g e (2 * (g + e) - δ) (incumbentValue n g e) p) ∧
    (∀ p q : History (n + 2), p ≠ q →
      ¬ Dominates g e (2 * (g + e) - δ) q p) := by
  refine ⟨⟨incumbentPlacement n, incumbent_score n g e _⟩, ?_, ?_⟩
  · intro p
    exact no_bound_pruning g e δ _ (le_of_lt hδ)
      (incumbent_slack n g e (lt_trans hδ hg) he) p
  · intro p q hpq
    exact no_dominance g e δ hδ hg p q hpq



theorem near_parameters (n : ℕ) : 0 < nearDelta n ∧ nearDelta n < 1 := by
  have hn0 : (0 : ℚ) ≤ n := by positivity
  have hn : (1 : ℚ) < n + 2 := by linarith
  constructor
  · unfold nearDelta
    positivity
  · unfold nearDelta
    exact (div_lt_one (by positivity)).mpr hn

theorem near_optimum (n : ℕ) :
    IsLeast {v : ℚ | ∃ a : Placement (n + 2),
      placementScore 1 1 (4 - nearDelta n) a = v} (nearOptimum n) := by
  have hd := near_parameters n
  exact exact_placement_optimum (n + 2) 1 1 (4 - nearDelta n)
    (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem near_ratio (n : ℕ) :
    incumbentValue n 1 1 / nearOptimum n = 1 + 7 / (4 * (n + 2 : ℚ) - 1) := by
  have hpair := twice_pairCount (n + 2)
  have hn : (0 : ℚ) < n + 2 := by positivity
  have hn1 : (0 : ℚ) < n + 1 := by positivity
  have hn0 : (0 : ℚ) ≤ n := by positivity
  have hden : (0 : ℚ) < 4 * (n + 2) - 1 := by linarith
  have hpEq : pairCount (n + 2) = (n + 2 : ℚ) * (n + 1) / 2 := by
    push_cast at hpair
    nlinarith
  simp only [incumbentValue, nearOptimum, nearDelta, hpEq]
  field_simp [ne_of_gt hn, ne_of_gt hn1, ne_of_gt hden]
  ring_nf
  have hden' : (7 : ℚ) + n * 4 ≠ 0 := by linarith
  field_simp [hden'] <;> ring

end HistoryPruning
