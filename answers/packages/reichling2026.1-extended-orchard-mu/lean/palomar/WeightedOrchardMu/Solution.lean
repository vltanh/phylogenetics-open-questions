module

public import WeightedOrchardMu.Proofs

public section

open WeightedOrchardMu

namespace WeightedOrchardMuChallenge

theorem terminal_reticulation_weight (g : Graph) (b q : ℕ)
    (hg : valid g) (hb : b ∈ g.taxa) (hq : parents g b = {q})
    (degree : 2 ≤ indegree g q) :
    R g q = 1 ∧ W g q = indegree g q - 1 := by
  exact WeightedOrchardMu.terminal_reticulation_weight g b q hg hb hq degree

theorem retained_endpoint_weight_loss (d A B : ℕ)
    (hd : 3 ≤ d) (hpaths : A ≤ B) :
    (d - 1) * B - (d - 2) * (B - A) = (d - 2) * A + B := by
  exact WeightedOrchardMu.retained_endpoint_weight_loss d A B hd hpaths

end WeightedOrchardMuChallenge
