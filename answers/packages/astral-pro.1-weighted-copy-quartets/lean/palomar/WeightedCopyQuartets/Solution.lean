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
  classical
  unfold orderedArmMass
  rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have h := Finset.sum_erase_add (arms.erase connector) (fun y => a x * b y) hx
  linarith

/-- Off-path directional total via endpoint terms and additive edge costs, equation (3).
For a simple graph path, take total to be the sum of all incoming directions. -/
theorem off_path_total {Vertex : Type*} (v : ℕ → Vertex) (n : ℕ)
    (total : Vertex → ℝ) (incoming : Vertex → Vertex → ℝ) :
    (∑ i ∈ Finset.range (n + 1), total (v i)) -
      (∑ i ∈ Finset.range n, (incoming (v i) (v (i + 1)) + incoming (v (i + 1)) (v i))) =
    (total (v 0) + total (v n)) / 2 +
      ∑ i ∈ Finset.range n, edgeCost total incoming (v i) (v (i + 1)) := by
  have averages (k : ℕ) :
      (∑ i ∈ Finset.range k, (total (v i) + total (v (i + 1))) / 2) =
        (∑ i ∈ Finset.range (k + 1), total (v i)) -
          (total (v 0) + total (v k)) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  simp only [edgeCost, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith [averages n]

/-- Cross-branch product after transport to a common virtual vertex, equation (4). -/
theorem virtual_merge_cross_total {L R : Type*}
    (left : Finset L) (right : Finset R)
    (massL costL : L → ℝ) (massR costR : R → ℝ) :
    crossPairMass left right massL costL massR costR =
      (∑ x ∈ left, massL x * costL x) * (∑ y ∈ right, massR y) +
      (∑ x ∈ left, massL x) * (∑ y ∈ right, massR y * costR y) := by
  classical
  unfold crossPairMass
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  · apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring

end WeightedCopyQuartetsChallenge
