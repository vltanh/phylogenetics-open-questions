module

public import VoteWeights.Chain
public import VoteWeights.RecoveryDefs
public import VoteWeights.BridgeVote
public import VoteWeights.Selection

@[expose] public noncomputable section

namespace VoteWeights

open Filter Finset
open scoped Classical Topology

theorem choose_from_votes {N : ℕ} (f g : Fin N → Trial)
    (votes : ∀ i, trialVotes (f i) = trialVotes (g i)) :
    chooseWeights f = chooseWeights g := by
  have hz : (∑ i, score (f i)) = ∑ i, score (g i) := by simp only [score, votes]
  rw [chooseWeights, chooseWeights, hz]

theorem majority_recovery (N d : ℕ) :
    trialProb N (samePartition d ![1,1,1]) = (771/1000)^N := by
  rw [← majorityVote_mass, ← selection_all]
  unfold trialProb
  apply sum_congr rfl
  intro f _
  have eq : samePartition d ![1,1,1] f ↔ ∀ i, majorityVote (f i) = true := by
    rw [samePartition, chain_partition_iff, funext_iff]
    simp [majorityVote]
  simp only [eq]

private lemma wins {N : ℕ} (d : ℕ) (f : Fin N → Trial)
    (yes : ∀ i, goodVote (f i) = true) (hz : 0 < ∑ i, score (f i)) :
    samePartition d (chooseWeights f) f := by
  rw [samePartition, chain_partition_iff, chooseWeights, ite_eq_left hz]
  funext i
  rw [weightedCVC_first]
  simpa [goodVote] using yes i

theorem weighted_recovery (N d : ℕ) (hN : 0 < N) :
    (9/10 : ℝ)^N / 25 ≤ trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  have h := selection_lower N trialMass goodVote score _ hN trialMass_nonneg score_bound (wins d)
  rw [goodVote_score, goodVote_mass] at h
  apply le_trans _ h
  conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
  exact le_of_eq (by ring)

theorem strict_recovery_gain (N d : ℕ) (hN : 21 ≤ N) :
    trialProb N (samePartition d ![1,1,1]) <
      trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  rw [majority_recovery]
  apply lt_of_lt_of_le _ (weighted_recovery N d (by omega))
  have h : ((771/1000 : ℝ)/(9/10))^N < 1/25 := by
    refine lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN) ?_
    norm_num
  rw [div_pow, div_lt_iff₀ (by positivity)] at h
  linarith

end VoteWeights
