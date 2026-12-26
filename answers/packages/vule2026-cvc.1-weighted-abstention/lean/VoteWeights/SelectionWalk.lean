module

public import VoteWeights.Recovery

@[expose] public noncomputable section

namespace VoteWeights

open Finset
open scoped Classical

private def winTrial (x : Trial) := if goodVote x then trialMass x else 0

private def winAt (n : ℕ) (k : ℤ) : ℝ :=
  ∑ f : Fin n → Trial, if (k:ℝ) < ∑ i, score (f i) then ∏ i, winTrial (f i) else 0

private lemma win_next_one (φ : ℝ → ℝ) :
    (∑ x, winTrial x * φ (score x)) =
      27/250 * φ 1 + 180/250 * φ 0 + 18/250 * φ (-1) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [winTrial, goodVote, trialMass, trialVotes, binaryVote, condVote, Option.elim,
    score, voteValue]
  ring

private lemma win_next (n : ℕ) (k : ℤ) :
    winAt (n+1) k =
      27/250 * winAt n (k-1) + 180/250 * winAt n k + 18/250 * winAt n (k+1) := by
  let φ (s : ℝ) := ∑ f : Fin n → Trial,
    if (k:ℝ) - s < ∑ i, score (f i) then ∏ i, winTrial (f i) else 0
  calc
    _ = ∑ x, winTrial x * φ (score x) := by
      unfold winAt
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Trial)), Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      dsimp [φ]
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        sub_lt_iff_lt_add', mul_ite, mul_zero]
    _ = _ := by
      rw [win_next_one]
      simp [winAt, φ]

private lemma win_zero (k : ℤ) : winAt 0 k = if k < 0 then 1 else 0 := by
  simp [winAt]

private def winMass (n : ℕ) (k : ℤ) := winAt n (k-1) - winAt n k

private lemma winMass_zero (k : ℤ) : winMass 0 k = if k = 0 then 1 else 0 := by
  simp only [winMass, win_zero]
  split_ifs <;> norm_num <;> omega

private lemma winMass_next (n : ℕ) (k : ℤ) :
    winMass (n+1) k =
      27/250 * winMass n (k-1) + 180/250 * winMass n k + 18/250 * winMass n (k+1) := by
  simp only [winMass, win_next, sub_add_cancel, add_sub_cancel_right]
  ring

private lemma winMass_nonneg (n : ℕ) (k : ℤ) : 0 ≤ winMass n k := by
  induction n generalizing k with
  | zero => rw [winMass_zero]; split <;> norm_num
  | succ n ih =>
    rw [winMass_next]
    have := ih (k-1)
    have := ih (k+1)
    have := ih k
    positivity

private lemma winMass_reflect (n k : ℕ) :
    winMass n (-(k : ℤ)) = (2/3)^k * winMass n k := by
  induction n generalizing k with
  | zero =>
    simp only [winMass_zero, neg_eq_zero, Nat.cast_eq_zero]
    split <;> simp_all
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [winMass_next, winMass_next,
        show -(↑(k+1) : ℤ)-1 = -↑(k+2) by omega,
        show -(↑(k+1) : ℤ)+1 = -↑k by omega,
        show (↑(k+1) : ℤ)-1 = ↑k by omega,
        show (↑(k+1) : ℤ)+1 = ↑(k+2) by omega,
        ih (k+2), ih k, ih (k+1)]
      ring

private def winDrift (n : ℕ) (k : ℤ) :=
  27/250 * winMass n k - 18/250 * winMass n (k+1)

private lemma winDrift_next (n : ℕ) (k : ℤ) :
    winDrift (n+1) k =
      27/250 * winDrift n (k-1) + 180/250 * winDrift n k + 18/250 * winDrift n (k+1) := by
  simp only [winDrift, winMass_next, sub_add_cancel, add_sub_cancel_right]
  ring

private lemma winDrift_nonneg (n : ℕ) (k : ℤ) (hk : 0 ≤ k) : 0 ≤ winDrift n k := by
  induction n generalizing k with
  | zero =>
    simp only [winDrift, winMass_zero, show k+1 ≠ 0 by omega, ite_false]
    split <;> norm_num
  | succ n ih =>
    rw [winDrift_next]
    have h := ih k hk
    have h' := ih (k+1) (by omega)
    rcases hk.eq_or_lt with rfl | lt
    · have edge : 0 ≤ winDrift n (0-1) + winDrift n 0 := by
        have reflect : winMass n (-1) = (2/3) * winMass n 1 := by
          simpa using winMass_reflect n 1
        norm_num [winDrift]
        linarith only [reflect, winMass_nonneg n 0]
      linear_combination (27/250) * edge + (153/250) * h + (18/250) * h'
    · have := ih (k-1) (by omega)
      positivity

private lemma win_growth (n : ℕ) : 9/10 * winAt n 0 ≤ winAt (n+1) 0 := by
  have h := winDrift_nonneg n 0 le_rfl
  simp only [winDrift, winMass, add_sub_cancel_right] at h
  rw [win_next]
  linarith only [h]

private def winCount : ℕ → ℤ → ℕ
  | 0, k => if k < 0 then 1 else 0
  | n+1, k => 27 * winCount n (k-1) + 180 * winCount n k + 18 * winCount n (k+1)

private lemma win_count (n : ℕ) (k : ℤ) :
    winAt n k = (winCount n k : ℝ) / 250^n := by
  induction n generalizing k with
  | zero => simp [win_zero, winCount]
  | succ n ih =>
    rw [win_next, winCount, ih, ih, ih]
    push_cast
    rw [pow_succ]
    ring

private lemma win_gain (n : ℕ) (h : 7 ≤ n) : (771/1000 : ℝ)^n < winAt n 0 := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [win_count, show winCount 7 0 = 11980014304030065 by decide]
    norm_num
  | succ n _ ih =>
    apply lt_of_lt_of_le _ (win_growth n)
    rw [pow_succ, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by norm_num : (771/1000 : ℝ) ≤ 9/10) (by positivity))
      (mul_lt_mul_of_pos_left ih (by norm_num))

private def secondCorrect (x : Trial) := x.2.2.1 == x.1

private def secondSafe (x : Trial) := secondCorrect x && decide (score x ≤ 0)

private lemma second_mass :
    (∑ x, if secondCorrect x then trialMass x else 0) = 3/5 ∧
    (∑ x, if secondSafe x then trialMass x else 0) = 147/250 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [secondCorrect, secondSafe, trialMass, trialVotes, binaryVote, condVote, Option.elim,
    score, voteValue]

private lemma win_factor {n : ℕ} (f : Fin n → Trial) :
    (∏ i, winTrial (f i)) =
      if ∀ i, goodVote (f i) = true then ∏ i, trialMass (f i) else 0 := by
  split
  · rename_i h
    simp [winTrial, h]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma win_probability (n d : ℕ) :
    winAt n 0 + (147/250)^n ≤ trialProb n (fun f => samePartition d (chooseWeights f) f) ∧
    trialProb n (fun f => samePartition d (chooseWeights f) f) ≤ winAt n 0 + (3/5)^n := by
  rw [← second_mass.2, ← second_mass.1, ← selection_all, ← selection_all]
  unfold winAt trialProb
  rw [← sum_add_distrib, ← sum_add_distrib]
  have h (f : Fin n → Trial) :
      let p := ∏ i, trialMass (f i)
      let a := if 0 < ∑ i, score (f i) then ∏ i, winTrial (f i) else 0
      let b := if samePartition d (chooseWeights f) f then p else 0
      a + (if ∀ i, secondSafe (f i) = true then p else 0) ≤ b ∧
        b ≤ a + (if ∀ i, secondCorrect (f i) = true then p else 0) := by
    have hp : 0 ≤ ∏ i, trialMass (f i) := prod_nonneg fun i _ => trialMass_nonneg _
    by_cases hz : 0 < ∑ i, score (f i)
    · have ns : ¬∀ i, secondSafe (f i) = true := by
        intro he
        exact hz.not_ge (sum_nonpos fun i _ => by
          simpa [secondSafe] using (Bool.and_eq_true_iff.mp (he i)).2)
      have eq : samePartition d (chooseWeights f) f ↔ ∀ i, goodVote (f i) = true := by
        rw [chooseWeights, ite_eq_left hz, samePartition, chain_partition_iff, funext_iff]
        simp [weightedCVC_first, goodVote]
      simp only [win_factor, eq, ns, hz, ite_true, ite_false, add_zero, le_refl, true_and]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · have eq : samePartition d (chooseWeights f) f ↔ ∀ i, secondCorrect (f i) = true := by
        rw [chooseWeights, ite_eq_right hz, samePartition, chain_partition_iff, funext_iff]
        simp [weightedCVC_second, secondCorrect]
      simp only [eq, hz, ite_false, zero_add, le_refl, and_true]
      split
      · rename_i h
        rw [ite_eq_left (fun i => (Bool.and_eq_true_iff.mp (h i)).1)]
      · split <;> positivity
  simp only [Int.cast_zero]
  exact ⟨sum_le_sum (fun f _ => (h f).1), sum_le_sum (fun f _ => (h f).2)⟩

/-- Adaptive weights recover the planted partition more often than
majority when the chain has at least five bridges. -/
theorem exact_recovery_gain (N d : ℕ) (hN : 5 ≤ N) :
    trialProb N (samePartition d ![1,1,1]) <
      trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  rw [majority_recovery]
  apply lt_of_lt_of_le _ (win_probability N d).1
  by_cases h : 7 ≤ N
  · exact lt_add_of_lt_of_nonneg (win_gain N h) (by positivity)
  rw [win_count]
  interval_cases N
  · rw [show winCount 5 0 = 205244462817 by decide]
    norm_num
  · rw [show winCount 6 0 = 50065177966065 by decide]
    norm_num

/-- On shorter nonempty chains the majority rule has higher recovery probability. -/
theorem exact_recovery_loss (N d : ℕ) (hN : 0 < N) (hsmall : N < 5) :
    trialProb N (fun f => samePartition d (chooseWeights f) f) <
      trialProb N (samePartition d ![1,1,1]) := by
  rw [majority_recovery]
  apply lt_of_le_of_lt (win_probability N d).2
  rw [win_count]
  interval_cases N
  · rw [show winCount 1 0 = 27 by decide]
    norm_num
  · rw [show winCount 2 0 = 10449 by decide]
    norm_num
  · rw [show winCount 3 0 = 3077109 by decide]
    norm_num
  · rw [show winCount 4 0 = 816037497 by decide]
    norm_num

theorem empty_chain_recovery (d : ℕ) :
    trialProb 0 (samePartition d ![1,1,1]) = 1 ∧
      trialProb 0 (fun f => samePartition d (chooseWeights f) f) = 1 := by
  rw [majority_recovery]
  have h := win_probability 0 d
  simp [win_zero] at h
  simp [h.1.antisymm h.2]

end VoteWeights
