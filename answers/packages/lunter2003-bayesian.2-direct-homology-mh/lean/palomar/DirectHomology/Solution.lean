import DirectHomology.Defs

namespace DirectHomologyChallenge

open DirectHomology
open scoped BigOperators

variable {k : ℕ} {lengths : Fin k → ℕ}

/-- Section 2. Merging incomparable blocks preserves feasibility. -/
theorem merge_preserves_feasibility (h : Homology lengths) (a b : Block lengths)
    (hh : IsFeasible h) (ha : a ∈ h) (hb : b ∈ h) (ne : a ≠ b)
    (hi : Incomparable h a b) : IsFeasible (merge h a b) := by
  sorry

/-- Section 2. Splitting a block yields a feasible structure and incomparable children. -/
theorem split_preserves_feasibility (h : Homology lengths) (a b : Block lengths)
    (hh : IsFeasible h) (ha : a.Nonempty) (hb : b.Nonempty)
    (hdis : Disjoint a b) (hu : a ∪ b ∈ h) :
    IsFeasible (split h a b) ∧ Incomparable (split h a b) a b := by
  sorry

/-- Theorem 1. Admissible split/merge moves connect the feasible homologies. -/
theorem connected_homologies (h h' : Homology lengths)
    (hh : IsFeasible h) (hh' : IsFeasible h') : Relation.ReflTransGen ConnectedMove h h' := by
  sorry

/-- Theorem 1. Summing anchor assignments and tree edges gives the proposal factor. -/
theorem split_merge_mass (n : ℕ) (cuts : List (Finset (Fin k))) (ε : ℚ)
    (a b : Block lengths) :
    splitMass n cuts ε a b = mergeMass n a b * guidedFactor cuts ε a b := by
  sorry

/-- Theorem 1. The MH flux is symmetric for nonnegative weights. -/
theorem mh_flux_symmetric (x y qxy qyx : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ qxy) (hq : 0 ≤ qyx) :
    mhFlux x y qxy qyx = mhFlux y x qyx qxy := by
  sorry

/-- Theorem 2. The one-block prefix count equals the number of display orders. -/
theorem prefix_count_matches_displays (h : Homology lengths) (fuel : ℕ) :
    prefixCount fuel h = (enumerateDisplays fuel h).length := by
  sorry

section Projection
variable {X H : Type} [Fintype X] [Fintype H] [DecidableEq H]

/-- Theorem 2. Projecting reversible flux preserves detailed balance. -/
theorem projected_flux_symmetric (mass : X → ℝ) (p : X → X → ℝ)
    (proj : X → H) (positive : ∀ h, 0 < marginal mass proj h)
    (db : ∀ x y, mass x * p x y = mass y * p y x) (h h' : H) :
    marginal mass proj h * projectionKernel mass p proj h h' =
      marginal mass proj h' * projectionKernel mass p proj h' h := by
  sorry

/-- Theorem 3. The restricted variational objective is the display objective of lifted functions. -/
theorem projected_objective_eq (mass : X → ℝ) (p : X → X → ℝ)
    (proj : X → H) (positive : ∀ h, 0 < marginal mass proj h)
    (f g : H → ℝ) :
    objective (marginal mass proj) (projectionKernel mass p proj) f g =
      objective mass p (f ∘ proj) (g ∘ proj) := by
  sorry

end Projection
end DirectHomologyChallenge
