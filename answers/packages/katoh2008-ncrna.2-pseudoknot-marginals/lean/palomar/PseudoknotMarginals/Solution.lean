import PseudoknotMarginals.Defs

open scoped BigOperators
namespace PseudoknotMarginalsChallenge
open PseudoknotMarginals

theorem frontier_exact (n width : ℕ) (weight : ℕ → ℕ → ℚ)
    (nonneg : ∀ i j, 0 ≤ weight i j) :
    0 < partition n width weight ∧
    forward n width weight n 0 = partition n width weight ∧
    ∀ e : Edge n, frontPairMass width weight e = pairMass width weight e := by
  sorry

theorem four_way_marginal_invariance {n m : ℕ}
    (p p' : Fin n → Fin n → ℚ) (a : Fin n → Fin m → ℚ)
    (q q' : Fin m → Fin m → ℚ) (hp : p = p') (hq : q = q')
    (i : Fin n) (k : Fin m) :
    fourWay p a q i k = fourWay p' a q' i k := by
  rw [hp, hq]

theorem four_endpoint_ambiguity :
    (∀ e : Edge 4, edgeMarginal cooccur e = edgeMarginal alternate e) ∧
    (∑ m : Matching 4, cooccur m) = 1 ∧
    (∑ m : Matching 4, alternate m) = 1 ∧
    crossingMass cooccur = 1 / 2 ∧ crossingMass alternate = 0 := by
  sorry

end PseudoknotMarginalsChallenge
