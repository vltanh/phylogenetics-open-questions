module

public import WeightedOrchardMu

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

theorem compact_injective {V U I : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : Circuit V) (K : Circuit U) (l : G.Labelling I) (m : K.Labelling I)
    (o : G.Order G.tips) (h : G.compact l = K.compact m) :
    ∃ e : V ≃ U, (∀ i, e (l i).val = (m i).val) ∧
      (∀ x, G.outside x = K.outside (e x)) ∧
      (∀ x y, y ∈ G.child x ↔ e y ∈ K.child (e x)) ∧
      (∀ x y, G.path x y = K.path (e x) (e y)) := by
  exact WeightedOrchardMu.compact_injective G K l m o h

end WeightedOrchardMuChallenge
