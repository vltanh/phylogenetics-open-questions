import PseudoknotMarginals.Defs

open scoped BigOperators

namespace PseudoknotMarginalsChallenge

open PseudoknotMarginals Finset

theorem partition_positive (n width : ℕ) (weight : ℕ → ℕ → ℚ)
    (nonneg : ∀ i j, 0 ≤ weight i j) : 0 < partition n width weight := by
  sorry

theorem frontier_layer_balance (n width : ℕ) (weight : ℕ → ℕ → ℚ) (i steps : ℕ) :
    (∑ target ∈ range (2 ^ width),
      forward n width weight (i + 1) target *
        backward n width weight steps (i + 1) target) =
    ∑ source ∈ range (2 ^ width), forward n width weight i source *
      backward n width weight (steps + 1) i source := by
  sorry

theorem frontier_forward_backward (n width : ℕ) (weight : ℕ → ℕ → ℚ) :
    forward n width weight n 0 = backward n width weight n 0 0 := by
  sorry

theorem crossing_frontier_fixture :
    forward 4 2 crossingWeights 4 0 = partition 4 2 crossingWeights ∧
    partition 4 2 crossingWeights = 16 ∧
    frontPairMass 2 crossingWeights e4 = pairMass 2 crossingWeights e4 ∧
    frontPairMass 2 crossingWeights f4 = pairMass 2 crossingWeights f4 ∧
    pairMass 2 crossingWeights e4 = 12 ∧ pairMass 2 crossingWeights f4 = 12 := by
  sorry

theorem four_way_marginal_invariance {n m : ℕ}
    (p p' : Fin n → Fin n → ℚ) (a : Fin n → Fin m → ℚ)
    (q q' : Fin m → Fin m → ℚ) (hp : p = p') (hq : q = q')
    (i : Fin n) (k : Fin m) :
    fourWay p a q i k = fourWay p' a q' i k := by
  sorry

theorem four_endpoint_ambiguity :
    (∀ e : Edge 4, edgeMarginal cooccur e = edgeMarginal alternate e) ∧
    (∑ m : Matching 4, cooccur m) = 1 ∧
    (∑ m : Matching 4, alternate m) = 1 ∧
    crossingMass cooccur = 1 / 2 ∧ crossingMass alternate = 0 := by
  sorry

end PseudoknotMarginalsChallenge
