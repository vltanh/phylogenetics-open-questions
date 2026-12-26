module

public import VoteWeights.BridgeVoteDefs
public import VoteWeights.ChainDefs

@[expose] public noncomputable section

namespace VoteWeights

open scoped Classical

def chooseWeights {N : ℕ} (f : Fin N → Trial) : Fin 3 → ℕ :=
  if 0 < ∑ i, score (f i) then ![3,1,1] else ![1,3,1]

def samePartition {N : ℕ} (d : ℕ) (w : Fin 3 → ℕ) (f : Fin N → Trial) : Prop :=
  (chainGraph d (fun i => weightedCVC w (f i))).Reachable =
    (chainGraph d (fun i => (f i).1)).Reachable

def trialProb (N : ℕ) (ev : (Fin N → Trial) → Prop) : ℝ :=
  ∑ f : Fin N → Trial, if ev f then ∏ i, trialMass (f i) else 0

end VoteWeights
