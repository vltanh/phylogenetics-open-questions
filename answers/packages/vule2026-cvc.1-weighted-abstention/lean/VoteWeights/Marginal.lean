module

public import VoteWeights.Recovery

@[expose] public noncomputable section

namespace VoteWeights

open Filter Finset
open scoped Classical Real Topology

theorem total_mass (N : ℕ) : trialProb N (fun _ => True) = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin N) (x : Trial) => trialMass x)
  simpa [trialProb, trialMass_sum] using h.symm

theorem tilted_recovery (N d : ℕ) :
    (9/10 : ℝ)^N - (√((9/10)^2 - (9/250)^2))^N ≤
      trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  apply selection_tilt N trialMass goodVote score _ _ _ trialMass_nonneg score_bound
    (by
      intro f yes hz
      rw [samePartition, chain_partition_iff, chooseWeights, ite_eq_left hz]
      funext i
      rw [weightedCVC_first]
      simpa [goodVote] using yes i) goodVote_mass goodVote_score (by norm_num)

theorem bridge_marginal {N : ℕ} (i : Fin N) (v : Trial → Bool) :
    trialProb N (fun f => v (f i) = true) = ∑ x, if v x then trialMass x else 0 := by
  have h := selection_first trialMass (fun x => if v x then 1 else 0) i
  simp only [trialMass_sum, one_pow, mul_one, mul_ite, mul_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro f _
  by_cases hv : v (f i) = true <;> simp [hv]

theorem majority_accuracy {N : ℕ} (i : Fin N) :
    trialProb N (fun f => weightedCVC ![1,1,1] (f i) = (f i).1) = 771/1000 := by
  simpa [majorityVote] using (bridge_marginal i majorityVote).trans majorityVote_mass

theorem weighted_accuracy {N : ℕ} (i : Fin N) :
    |trialProb N (fun f => weightedCVC (chooseWeights f) (f i) = (f i).1) - 9/10| ≤
      (√(1 - (3/100)^2))^N := by
  have err := selection_error N trialMass score _ trialMass_nonneg score_bound
    trialMass_sum score_mean (by norm_num)
  rw [← goodVote_mass, ← bridge_marginal i, trialProb, trialProb, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum ?_) err)
  intro f _
  have hp : 0 ≤ ∏ j, trialMass (f j) := prod_nonneg (fun _ _ => trialMass_nonneg _)
  by_cases hz : 0 < ∑ j, score (f j)
  · simp [chooseWeights, hz, weightedCVC_first, goodVote, not_le.mpr hz]
  · rw [ite_eq_left (le_of_not_gt hz)]
    split_ifs <;> simp [abs_of_nonneg hp, hp]

private lemma second_mass :
    (∑ x : Trial, if x.2.2.1 == x.1 then trialMass x else 0) = 3/5 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [trialMass, trialVotes, binaryVote, condVote, Option.elim]

theorem recovery_upper (N d : ℕ) :
    trialProb N (fun f => samePartition d (chooseWeights f) f) ≤
      (9/10 : ℝ)^N + (3/5 : ℝ)^N := by
  rw [← goodVote_mass, ← second_mass, ← selection_all, ← selection_all, ← sum_add_distrib]
  apply sum_le_sum
  intro f _
  have hp : 0 ≤ ∏ j, trialMass (f j) := prod_nonneg (fun _ _ => trialMass_nonneg _)
  by_cases part : samePartition d (chooseWeights f) f
  · rw [ite_eq_left part]
    rw [samePartition, chain_partition_iff, funext_iff, chooseWeights] at part
    split at part
    · have a : ∀ i, goodVote (f i) = true := by simpa [goodVote, weightedCVC_first] using part
      rw [ite_eq_left a]
      split <;> linarith
    · have b : ∀ i, ((f i).2.2.1 == (f i).1) = true := by simpa [weightedCVC_second] using part
      rw [ite_eq_left b]
      split <;> linarith
  · rw [ite_eq_right part]
    split_ifs <;> linarith

theorem recovery_limit (d : ℕ) :
    Tendsto (fun N => trialProb N (fun f => samePartition d (chooseWeights f) f))
      atTop (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ (fun N => recovery_upper N d)
  intro N
  exact sum_nonneg (fun f _ => by split; exact prod_nonneg (fun _ _ => trialMass_nonneg _); exact le_rfl)

theorem relative_recovery (d : ℕ) :
    Tendsto (fun N => trialProb N (fun f => samePartition d (chooseWeights f) f) / (9/10)^N)
      atTop (nhds 1) := by
  have left := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0:ℝ) ≤ √((9/10)^2 - (9/250)^2) / (9/10))
      (by rw [div_lt_one (by norm_num)]
          exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)))
  have right := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (3/5)/(9/10)) (by norm_num))
  rw [sub_zero] at left
  rw [add_zero] at right
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le left right
  · intro n
    simpa only [sub_div, div_self (by positivity : (9:ℝ)^n / 10^n ≠ 0), div_pow] using
      div_le_div_of_nonneg_right (tilted_recovery n d) (by positivity : 0 ≤ (9/10:ℝ)^n)
  · intro n
    simpa only [add_div, div_self (by positivity : (9:ℝ)^n / 10^n ≠ 0), div_pow] using
      div_le_div_of_nonneg_right (recovery_upper n d) (by positivity : 0 ≤ (9/10:ℝ)^n)

end VoteWeights
