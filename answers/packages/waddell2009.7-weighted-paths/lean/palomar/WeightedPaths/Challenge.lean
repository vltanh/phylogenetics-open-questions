import WeightedPaths.Defs

open scoped BigOperators

namespace WeightedPaths

/-- Equation (1) determines nonnegative feasible vertex prices. -/
theorem postorder_feasible {N m : ℕ} (T : Rooted N) (R : Fin m → Request N) :
    ∃ p : Fin N → ℝ, prices T R p ∧ feasible T R p := by
  sorry

/-- Theorem 1, certificate bound for every vertex-disjoint packing. -/
theorem certificate_bound {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (p : Fin N → ℝ) (hp : feasible T R p) (P : Finset (Fin m))
    (hP : packing T R P) :
    (∑ i ∈ P, (R i).weight) ≤ ∑ v, p v := by
  sorry

/-- Theorem 1, tight paths cover all positive-price vertices. -/
theorem tight_packing {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (p : Fin N → ℝ) (hp : prices T R p) :
    ∃ P : Finset (Fin m), packing T R P ∧
      (∀ i ∈ P, tight T (R i) p) ∧
      (∀ v, 0 < p v → ∃ i ∈ P, v ∈ requestPath T (R i)) ∧
      (∑ i ∈ P, (R i).weight) = ∑ v, p v := by
  sorry

/-- Section 2, removing a reserved path removes exactly its price total. -/
theorem reserved_path_cost {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (p : Fin N → ℝ) (hp : prices T R p) (v a : Fin N) (ha : a ∈ subtree T v) :
    optimum T R (subtree T v) - optimum T R (subtree T v \ path T v a) =
      ∑ x ∈ path T v a, p x := by
  sorry

/-- Section 3, the root offset that preserves point values across a union. -/
theorem linked_values (oldRoot newRoot below : ℝ) :
    newRoot + ((oldRoot - newRoot) + below) = oldRoot + below := by
  sorry

end WeightedPaths
