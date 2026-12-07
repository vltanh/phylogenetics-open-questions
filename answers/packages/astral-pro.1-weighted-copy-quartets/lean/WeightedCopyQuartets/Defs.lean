import Mathlib

open scoped BigOperators

namespace WeightedCopyQuartets

/-- Sum of the ordered two-arm products after excluding the connector direction. -/
noncomputable def orderedArmMass {Arm : Type*} [DecidableEq Arm]
    (arms : Finset Arm) (connector : Arm) (a b : Arm → ℝ) : ℝ :=
  ∑ x ∈ arms.erase connector,
    ∑ y ∈ (arms.erase connector).erase x, a x * b y

/-- Edge cost that subtracts both directional contributions along an excluded path. -/
noncomputable def edgeCost {Vertex : Type*} (total : Vertex → ℝ)
    (incoming : Vertex → Vertex → ℝ) (u v : Vertex) : ℝ :=
  (total u + total v) / 2 - incoming u v - incoming v u

/-- Sum of the cross terms for copy leaves in two branches at their merge vertex. -/
noncomputable def crossPairMass {L R : Type*}
    (left : Finset L) (right : Finset R)
    (massL costL : L → ℝ) (massR costR : R → ℝ) : ℝ :=
  ∑ x ∈ left, ∑ y ∈ right, massL x * massR y * (costL x + costR y)

end WeightedCopyQuartets
