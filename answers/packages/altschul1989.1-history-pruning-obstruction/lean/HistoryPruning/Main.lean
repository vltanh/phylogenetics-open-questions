import HistoryPruning.Semantics

open scoped BigOperators

namespace HistoryPruning

theorem history_realized {n : ℕ} (p : History n) :
    ∃ r : Rank n, rankMatrix r = p.val := by
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp p.property
  exact ⟨r, hr⟩

theorem history_diagonal {n : ℕ} (p : History n) (i : Fin n) :
    p.val i i = .tied := by
  obtain ⟨r, hr⟩ := history_realized p
  rw [← hr]
  simp [rankMatrix]

theorem history_swap {n : ℕ} (p : History n) (i j : Fin n) :
    p.val j i = flip (p.val i j) := by
  obtain ⟨r, hr⟩ := history_realized p
  rw [← hr]
  exact cmp_swap _ _

theorem histories_differ_on_pair {n : ℕ} (p q : History n) (hne : p ≠ q) :
    ∃ ij ∈ rowPairs n, p.val ij.1 ij.2 ≠ q.val ij.1 ij.2 := by
  classical
  by_contra h
  push_neg at h
  apply hne
  apply Subtype.ext
  funext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h (i, j) (by simp [rowPairs, hij])
  · subst j
    rw [history_diagonal, history_diagonal]
  · rw [history_swap p j i, history_swap q j i]
    congr 1
    exact h (j, i) (by simp [rowPairs, hij])


theorem rank_reverse {n : ℕ} (p : Rank n) :
    rankMatrix (reverseRank p) = reverseMatrix (rankMatrix p) := by
  funext i j
  have hi := (p i).isLt
  have hj := (p j).isLt
  simp only [rankMatrix, reverseRank, reverseMatrix, Fin.val_rev]
  unfold cmp
  split_ifs <;> simp_all [flip] <;> omega

theorem reverse_realized {n : ℕ} (p : History n) :
    ∃ r : History n, r.val = reverseMatrix p.val := by
  obtain ⟨a, ha⟩ := history_realized p
  refine ⟨asHistory (reverseRank a), ?_⟩
  change rankMatrix (reverseRank a) = reverseMatrix p.val
  rw [rank_reverse, ha]

theorem tied_realized (n : ℕ) : ∃ r : History n, r.val = tiedMatrix n := by
  cases n with
  | zero =>
      refine ⟨asHistory (fun i => i), ?_⟩
      funext i
      exact Fin.elim0 i
  | succ n =>
      refine ⟨asHistory (fun _ => 0), ?_⟩
      funext i j
      simp [asHistory, rankMatrix, tiedMatrix]

theorem completed_history_realization {n : ℕ} (p r : History n) :
    ∃ a : Placement n, ∀ g e s : ℚ,
      placementScore g e s a = completionCost g e s p.val r.val := by
  obtain ⟨p', hp⟩ := history_realized p
  obtain ⟨r', hr⟩ := history_realized r
  refine ⟨stagedPlacement p' r', ?_⟩
  intro g e s
  simpa [hp, hr] using staged_score g e s p' r'

theorem prefix_formula {n : ℕ} (g e δ : ℚ) (p : History n) :
    prefixCost g e (2 * (g + e) - δ) p =
      2 * (g + e) * pairCount n - δ * tieCount p := by
  unfold prefixCost tieCount pairCount
  simp_rw [pair_prefix_formula]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

theorem sync_completion {n : ℕ} (g e s : ℚ) (p : History n) :
    completionCost g e s p.val (tiedMatrix n) = prefixCost g e s p := by
  unfold completionCost prefixCost tiedMatrix
  apply Finset.sum_congr rfl
  intro ij _
  exact pair_sync g e s _

/-- The exposure formula on all pairs, with no combinatorial hypothesis hidden
in a separate certificate. -/
theorem exposure_identity {n : ℕ} (g e δ : ℚ) (p q : History n) :
    completionCost g e (2 * (g + e) - δ) q.val (reverseMatrix p.val) -
      completionCost g e (2 * (g + e) - δ) p.val (reverseMatrix p.val) =
      (g - δ) * mergeCount p q + δ * splitCount p q + g * reversalCount p q := by
  unfold completionCost mergeCount splitCount reversalCount reverseMatrix
  rw [← Finset.sum_sub_distrib]
  simp_rw [pair_exposure_identity]
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- Every ordered partition is the unique cheapest prefix for its reversed
suffix, even against all other ordered partitions simultaneously. -/
theorem every_history_exposed {n : ℕ} (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (p q : History n) (hne : p ≠ q) :
    completionCost g e (2 * (g + e) - δ) p.val (reverseMatrix p.val) <
      completionCost g e (2 * (g + e) - δ) q.val (reverseMatrix p.val) := by
  unfold completionCost
  apply Finset.sum_lt_sum
  · intro ij _
    exact pair_exposure_le g e δ (le_of_lt hδ) (le_of_lt hg) _ _
  · obtain ⟨ij, hij, hd⟩ := histories_differ_on_pair p q hne
    exact ⟨ij, hij, pair_exposure_lt g e δ hδ hg _ _ hd⟩

theorem no_dominance {n : ℕ} (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (p q : History n) (hne : p ≠ q) :
    ¬ Dominates g e (2 * (g + e) - δ) q p := by
  intro hd
  obtain ⟨r, hr⟩ := reverse_realized p
  have hle := hd r
  rw [hr] at hle
  exact (not_le_of_gt (every_history_exposed g e δ hδ hg p q hne)) hle

theorem prefix_le {n : ℕ} (g e δ : ℚ) (hδ : 0 ≤ δ) (p : History n) :
    prefixCost g e (2 * (g + e) - δ) p ≤ 2 * (g + e) * pairCount n := by
  rw [prefix_formula]
  have ht : 0 ≤ tieCount p := by
    unfold tieCount
    apply Finset.sum_nonneg
    intro ij _
    unfold indicator
    split_ifs <;> norm_num
  exact sub_le_self _ (mul_nonneg hδ ht)

theorem no_bound_pruning {n : ℕ} (g e δ U : ℚ) (hδ : 0 ≤ δ)
    (hU : 2 * (g + e) * pairCount n < U) (p : History n) :
    ¬ BoundPrunable g e (2 * (g + e) - δ) U p := by
  intro hp
  obtain ⟨r, hr⟩ := tied_realized n
  have hle := hp r
  rw [hr, sync_completion] at hle
  exact (not_le_of_gt (lt_of_le_of_lt (prefix_le g e δ hδ p) hU)) hle

/-- The synchronous alignment is an actual two-column matrix. -/

theorem synchronous_valid (n : ℕ) : ValidAlignment (synchronous n) := by
  intro i
  simp [synchronous]

theorem synchronous_score (n : ℕ) (g e s : ℚ) :
    alignmentScore g e s (synchronous n) = s * pairCount n := by
  simp [alignmentScore, familyScore, synchronous, project, score, pairCount,
    nsmul_eq_mul, mul_comm]

theorem exact_optimum (n : ℕ) (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e)) :
    IsLeast {v : ℚ | ∃ a : List (Finset (Fin n)),
      ValidAlignment a ∧ alignmentScore g e s a = v} (s * pairCount n) := by
  constructor
  · exact ⟨synchronous n, synchronous_valid n, synchronous_score n g e s⟩
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact alignment_lower_bound g e s hg he hs hsmax a ha

end HistoryPruning
