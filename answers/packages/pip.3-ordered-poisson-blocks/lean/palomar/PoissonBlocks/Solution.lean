import PoissonBlocks.Defs

set_option autoImplicit false

open scoped BigOperators

namespace PoissonBlocksChallenge

open PoissonBlocks

/-- A spatial interval removes a contiguous subsequence in the coordinate order. -/
theorem interval_contiguous {n : ℕ} (x : Fin n → ℝ) (order : Monotone x)
    (lo hi : ℝ) (i j k : Fin n) (ij : i ≤ j) (jk : j ≤ k)
    (first : lo < x i) (last : x k < hi) :
    lo < x j ∧ x j < hi := by
  sorry

/-- The forward calculation equals the sum over all consecutive allocations. -/
theorem ordered_forward {C : Type} (pieces : List (Piece C)) (xs : List C) :
    forward pieces xs = explicitEmission pieces xs := by
  sorry

/-- With one cell there is the original ordered Poisson factorial likelihood. -/
theorem single_cell_likelihood {C : Type} (mass : ℝ) (intensity : C → ℝ)
    (xs : List C) :
    forward [.cell mass intensity] xs =
      Real.exp (-mass) * (xs.map intensity).prod / (Nat.factorial xs.length : ℝ) := by
  sorry

/-- The point-birth weight is the integral of survival over the last eligible interval. -/
theorem tail_mass_integrated (lambda mu length : ℝ)
    (positiveDeath : 0 < mu) (nonnegativeLength : 0 ≤ length) :
    (∫ t in (0:ℝ)..length, lambda * Real.exp (-mu*t)) =
      tailMass lambda mu length := by
  sorry

/-- A prior-reversible proposal takes only the likelihood ratio at an event move. -/
theorem prior_acceptance_balance (pxy pyx priorx priory lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly)
    (priorBalance : priorx*pxy = priory*pyx) :
    priorx * flow lx pxy (ly/lx) = priory * flow ly pyx (lx/ly) := by
  sorry

/-- Uniform elementary alignment moves require the forward/reverse count ratio. -/
theorem alignment_acceptance_balance (dx dy : ℕ) (lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly) (moveX : 0 < dx) (moveY : 0 < dy) :
    flow lx (1/(dx : ℝ)) (ly/lx*((dx : ℝ)/dy)) =
      flow ly (1/(dy : ℝ)) (lx/ly*((dy : ℝ)/dx)) := by
  sorry

end PoissonBlocksChallenge
