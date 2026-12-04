import BiasedDepthMoments.Defs

open scoped BigOperators
open BiasedDepthMoments

namespace BiasedDepthMomentsChallenge

theorem profile_split_increment (before after : List WeightedLeaf) (v : WeightedLeaf)
    (q : ℕ) (z x : ℝ) :
    listProfile q z (before ++ daughters v x ++ after) =
      listProfile q z (before ++ [v] ++ after) + delta q z v x := by
  sorry

theorem symmetric_daughter_powers (q : ℕ) (x : ℝ) :
    daughterPowers q x = symmetricPower (x * (1 - x)) q := by
  sorry

theorem finite_law_joint_step {I J G : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype G] (leaf : J → WeightedLeaf)
    (w x : G → ℝ) (q : I → ℕ) (z : I → ℝ)
    (massSum : (∑ j, (leaf j).mass) = 1) (weightSum : (∑ g, w g) = 1) :
    (∑ j, ∑ g, (leaf j).mass * w g *
      ∏ i, (profile leaf (q i) (z i) + delta (q i) (z i) (leaf j) (x g))) =
    (∏ i, profile leaf (q i) (z i)) +
      ∑ A ∈ (Finset.univ : Finset I).powerset.erase ∅,
        (∑ g, w g * ∏ i ∈ A, (z i * daughterPowers (q i) (x g) - 1)) *
        profile leaf (1 + ∑ i ∈ A, q i) (∏ i ∈ A, z i) *
        ∏ i ∈ (Finset.univ : Finset I) \ A, profile leaf (q i) (z i) := by
  sorry

end BiasedDepthMomentsChallenge
