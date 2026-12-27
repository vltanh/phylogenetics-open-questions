module

public import VoteWeights.BridgeVoteDefs

public noncomputable section

namespace VoteWeights

open Finset

theorem weightedCVC_majority (x : Trial) :
    weightedCVC ![1,1,1] x = true ↔ majority true (trialVotes x) := by
  have all (i : Fin 3) : (![1,1,1] : Fin 3 → ℕ) i = 1 := by
    fin_cases i <;> rfl
  simp only [weightedCVC, all, sum_boole, Nat.cast_id, decide_eq_true_eq,
    majority, yesVotes, eligibleVotes, ite_true]

theorem weightedCVC_first (x : Trial) : weightedCVC ![3,1,1] x = x.2.1 := by
  rcases x with ⟨t, a, b, _ | c⟩
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl

theorem weightedCVC_second (x : Trial) : weightedCVC ![1,3,1] x = x.2.2.1 := by
  rcases x with ⟨t, a, b, _ | c⟩
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl

theorem trialMass_nonneg (x : Trial) : 0 ≤ trialMass x := by
  rcases x with ⟨t, a, b, _ | c⟩
  · cases t <;> cases a <;> cases b <;>
      norm_num [trialMass, trialVotes, binaryVote, condVote, Option.elim]
  · cases t <;> cases a <;> cases b <;> cases c <;>
      norm_num [trialMass, trialVotes, binaryVote, condVote, Option.elim]

theorem score_bound (x : Trial) : |score x| ≤ 1 := by
  rcases x with ⟨t, a, b, _ | c⟩
  · cases a <;> cases b <;> norm_num [score, trialVotes, binaryVote, voteValue, Option.elim]
  · cases a <;> cases b <;> cases c <;>
      norm_num [score, trialVotes, binaryVote, voteValue, Option.elim]

theorem trialMass_sum : ∑ x, trialMass x = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [trialMass, trialVotes, binaryVote, condVote, Option.elim]

theorem goodVote_mass : (∑ x, if goodVote x then trialMass x else 0) = 9/10 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [goodVote, trialMass, trialVotes, binaryVote, condVote, Option.elim]

theorem majorityVote_mass : (∑ x, if majorityVote x then trialMass x else 0) = 771/1000 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [majorityVote, weightedCVC, Fin.sum_univ_three, trialMass, trialVotes,
    binaryVote, condVote, Option.elim]

theorem goodVote_score : (∑ x, if goodVote x then trialMass x * score x else 0) = 9/250 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [goodVote, trialMass, trialVotes, binaryVote, condVote, Option.elim, score, voteValue]

theorem score_mean : (∑ x, trialMass x * score x) = 3/100 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
  norm_num [trialMass, trialVotes, binaryVote, condVote, Option.elim, score, voteValue]

end VoteWeights
