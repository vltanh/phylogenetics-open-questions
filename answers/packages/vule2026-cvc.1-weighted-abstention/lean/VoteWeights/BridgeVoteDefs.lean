module

public import VoteWeights.Defs

@[expose] public section

namespace VoteWeights

abbrev Trial := Bool × Bool × Bool × Option Bool

def binaryVote (b : Bool) : Vote := if b then Vote.yes else Vote.no

def trialVotes (x : Trial) : Fin 3 → Vote :=
  ![binaryVote x.2.1, binaryVote x.2.2.1, x.2.2.2.elim Vote.abstain binaryVote]

noncomputable def trialMass (x : Trial) : ℝ :=
  (1/2) * condVote 1 (9/10) x.1 (trialVotes x 0) *
    condVote 1 (3/5) x.1 (trialVotes x 1) *
    condVote (1/2) (3/5) x.1 (trialVotes x 2)

def weightedCVC (w : Fin 3 → ℕ) (x : Trial) : Bool :=
  let yes := ∑ i, if trialVotes x i = Vote.yes then w i else 0
  let eligible := ∑ i, if trialVotes x i ≠ Vote.abstain then w i else 0
  decide (0 < yes ∧ eligible ≤ 2 * yes)

def goodVote (x : Trial) : Bool := x.2.1 == x.1

def majorityVote (x : Trial) : Bool := weightedCVC ![1,1,1] x == x.1

noncomputable def score (x : Trial) : ℝ :=
  voteValue (trialVotes x 2) * (voteValue (trialVotes x 0) - voteValue (trialVotes x 1)) / 2

end VoteWeights
