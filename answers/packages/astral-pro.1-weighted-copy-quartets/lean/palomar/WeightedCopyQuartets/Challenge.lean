import WeightedCopyQuartets.Defs

open scoped BigOperators
open WeightedCopyQuartets

namespace WeightedCopyQuartetsChallenge

/-- Ordered pair source in two distinct arms, equation (2). -/
theorem distinct_arm_source {Arm : Type*} [DecidableEq Arm]
    (arms : Finset Arm) (connector : Arm) (a b : Arm → ℝ) :
    orderedArmMass arms connector a b =
      (∑ x ∈ arms.erase connector, a x) * (∑ y ∈ arms.erase connector, b y) -
      ∑ x ∈ arms.erase connector, a x * b x := by
  sorry

/-- Off-path directional total via endpoint terms and additive edge costs, equation (3).
For a simple graph path, take total to be the sum of all incoming directions. -/
theorem off_path_total {Vertex : Type*} (v : ℕ → Vertex) (n : ℕ)
    (total : Vertex → ℝ) (incoming : Vertex → Vertex → ℝ) :
    (∑ i ∈ Finset.range (n + 1), total (v i)) -
      (∑ i ∈ Finset.range n, (incoming (v i) (v (i + 1)) + incoming (v (i + 1)) (v i))) =
    (total (v 0) + total (v n)) / 2 +
      ∑ i ∈ Finset.range n, edgeCost total incoming (v i) (v (i + 1)) := by
  sorry

/-- Cross-branch product after transport to a common virtual vertex, equation (4). -/
theorem virtual_merge_cross_total {L R : Type*}
    (left : Finset L) (right : Finset R)
    (massL costL : L → ℝ) (massR costR : R → ℝ) :
    crossPairMass left right massL costL massR costR =
      (∑ x ∈ left, massL x * costL x) * (∑ y ∈ right, massR y) +
      (∑ x ∈ left, massL x) * (∑ y ∈ right, massR y * costR y) := by
  sorry

end WeightedCopyQuartetsChallenge
