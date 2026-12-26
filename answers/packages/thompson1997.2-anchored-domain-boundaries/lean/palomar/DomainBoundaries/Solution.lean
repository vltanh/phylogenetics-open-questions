import DomainBoundaries.Defs

namespace DomainBoundariesChallenge

open DomainBoundaries

theorem oriented_recurrence_exact (g : Grid) (i j : ℕ) :
    isMaximum {s | ∃ path, pathEval g path 0 0 .paired 0 = some (i, j, .paired, s)}
      (pairedScore g i j) := by
  sorry

theorem common_boundary_optimum {m h : ℕ} (g : Group m h)
    (hPositive : 0 < h) (hWeights : ∀ i, 0 < (g i).weight) :
    isMaximum {value | ∃ c : BoundaryChoice g, tupleScore g c = some value} (optimum g) := by
  sorry

theorem boundary_ties_factor {m h : ℕ} (g : Group m h)
    (hPositive : 0 < h) (hWeights : ∀ i, 0 < (g i).weight) (c : BoundaryChoice g) :
    (∃ value, tupleScore g c = some value ∧ optimum g = some value) ↔
      sideOptimal g .before c.left c.targetLeft ∧ sideOptimal g .after c.right c.targetRight := by
  sorry

theorem oriented_error_bound (g g' : Grid) (ε : ℚ) (hε : 0 ≤ ε)
    (hEdge : gridPerturbation g g' ε) (i j : ℕ) :
    (pairedScore g i j = none ∧ pairedScore g' i j = none) ∨
      ∃ a b, pairedScore g i j = some a ∧ pairedScore g' i j = some b ∧
        |a - b| ≤ (↑i + ↑j) * ε := by
  sorry

theorem aggregate_error_bound {m h : ℕ} (g g' : Group m h) (side : Side) (ε : Fin h → ℚ)
    (hε : ∀ i, 0 ≤ ε i) (hWeights : ∀ i, 0 < (g i).weight ∧ (g i).weight = (g' i).weight)
    (hGrids : ∀ i s, gridPerturbation (quadrant (g i) s) (quadrant (g' i) s) (ε i)) :
    tablePerturbation (aggregateSide g side) (aggregateSide g' side) (sideBudget g side ε) := by
  sorry

theorem boundary_perturbation_band {m : ℕ} (f f' : Fin m → Option ℚ) (E : ℚ)
    (hE : 0 ≤ E) (hTable : tablePerturbation f f' E)
    (r : Fin m) (rValue : ℚ) (hScore : f' r = some rValue)
    (hOptimal : ∀ j v, f' j = some v → v ≤ rValue) :
    ∃ value, f r = some value ∧ ∀ j v, f j = some v → v - value ≤ 2 * E := by
  sorry

end DomainBoundariesChallenge
