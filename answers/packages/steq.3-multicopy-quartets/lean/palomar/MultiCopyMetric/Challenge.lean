module

public import Mathlib

@[expose] public section

namespace MultiCopyMetric

open scoped BigOperators

-- This is the expected mass of distinct witness species, with one in Z
-- and the other outside Z. The finite set has already excluded s and t.
noncomputable def witnessMass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) : ℝ :=
  ∑ s ∈ species, ∑ t ∈ species.erase s, mass s * (1 - mass t)

-- The remaining two copies are in different arms, both outside arm i.
noncomputable def distinctArmMass {I : Type} [DecidableEq I]
    (arms : Finset I) (i : I) (r t : I → ℝ) : ℝ :=
  ∑ j ∈ arms.erase i, ∑ l ∈ (arms.erase i).erase j, r j * t l

noncomputable def halfEdge (a b c : ℝ) : ℝ :=
  ((b - 1) * (c - 1) + a - 1) / 2

end MultiCopyMetric

open MultiCopyMetric

namespace MultiCopyMetricChallenge

theorem distinct_witness_mass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) :
    let B := ∑ r ∈ species, mass r
    let C := ∑ r ∈ species, mass r ^ 2
    witnessMass species mass = B * ((species.card : ℝ) - 1 - B) + C := by
  sorry

theorem distinct_outside_arm_mass {I : Type} [DecidableEq I]
    (arms : Finset I) {i : I} (hi : i ∈ arms) (r t : I → ℝ)
    (hr : ∑ j ∈ arms, r j = 1) (ht : ∑ j ∈ arms, t j = 1) :
    distinctArmMass arms i r t =
      (1 - r i) * (1 - t i) - (∑ j ∈ arms, r j * t j) + r i * t i := by
  sorry

-- A world is one realized representative choice, or one choice of copies
-- for a queried four-set. The quartet numerator is counted at both ends.
theorem weighted_two_branchpoint_identity {W V : Type} [Fintype W] [Fintype V]
    (weight count : W → ℝ) (atNode : W → V → ℝ)
    (incidence : ∀ w, ∑ v, atNode w v = 2 * count w) :
    (∑ v, ∑ w, weight w * atNode w v) / 2 = ∑ w, weight w * count w := by
  sorry

theorem half_edges_sum_to_local_separation (a b c : ℝ) :
    halfEdge a b c + halfEdge b a c = c * (a + b - 2) / 2 := by
  sorry

end MultiCopyMetricChallenge
