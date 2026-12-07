module

public import MultiCopyMetric.Proofs

public section

open scoped BigOperators
open MultiCopyMetric

namespace MultiCopyMetricChallenge

theorem distinct_witness_mass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) :
    let B := ∑ r ∈ species, mass r
    let C := ∑ r ∈ species, mass r ^ 2
    witnessMass species mass = B * ((species.card : ℝ) - 1 - B) + C := by
  exact MultiCopyMetric.distinct_witness_mass species mass

theorem distinct_outside_arm_mass {I : Type} [DecidableEq I]
    (arms : Finset I) {i : I} (hi : i ∈ arms) (r t : I → ℝ)
    (hr : ∑ j ∈ arms, r j = 1) (ht : ∑ j ∈ arms, t j = 1) :
    distinctArmMass arms i r t =
      (1 - r i) * (1 - t i) - (∑ j ∈ arms, r j * t j) + r i * t i := by
  exact MultiCopyMetric.distinct_outside_arm_mass arms hi r t hr ht

-- A world is one realized representative choice, or one choice of copies
-- for a queried four-set. The quartet numerator is counted at both ends.
theorem weighted_two_branchpoint_identity {W V : Type} [Fintype W] [Fintype V]
    (weight count : W → ℝ) (atNode : W → V → ℝ)
    (incidence : ∀ w, ∑ v, atNode w v = 2 * count w) :
    (∑ v, ∑ w, weight w * atNode w v) / 2 = ∑ w, weight w * count w := by
  exact MultiCopyMetric.weighted_two_branchpoint_identity weight count atNode incidence

theorem half_edges_sum_to_local_separation (a b c : ℝ) :
    halfEdge a b c + halfEdge b a c = c * (a + b - 2) / 2 := by
  exact MultiCopyMetric.half_edges_sum_to_local_separation a b c

end MultiCopyMetricChallenge
