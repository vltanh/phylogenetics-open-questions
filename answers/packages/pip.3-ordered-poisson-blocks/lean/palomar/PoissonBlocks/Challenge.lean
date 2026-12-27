module

public import PoissonBlocks.Defs

public section

namespace PoissonBlocks

theorem interval_contiguous {n : ℕ} (x : Fin n → ℝ) (order : Monotone x)
    (lo hi : ℝ) (i j k : Fin n) (ij : i ≤ j) (jk : j ≤ k)
    (first : lo < x i) (last : x k < hi) :
    lo < x j ∧ x j < hi := by
  sorry

theorem ordered_forward {C : Type} (pieces : List (Piece C)) (xs : List C) :
    forward pieces xs = allocationWeight xs pieces 0 ⟨xs.length, Nat.lt_succ_self _⟩ := by
  sorry

theorem single_cell_likelihood {C : Type} (mass : ℝ) (intensity : C → ℝ)
    (xs : List C) :
    forward [.cell mass intensity] xs =
      Real.exp (-mass) * (xs.map intensity).prod / (Nat.factorial xs.length : ℝ) := by
  sorry

theorem tail_mass_integrated (lambda mu length : ℝ)
    (positiveDeath : 0 < mu) (_nonnegativeLength : 0 ≤ length) :
    (∫ t in (0:ℝ)..length, lambda * Real.exp (-mu*t)) =
      tailMass lambda mu length := by
  sorry

theorem prior_acceptance_balance (pxy pyx priorx priory lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly)
    (priorBalance : priorx*pxy = priory*pyx) :
    priorx * flow lx pxy (ly/lx) = priory * flow ly pyx (lx/ly) := by
  sorry

theorem alignment_acceptance_balance (dx dy : ℕ) (lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly) (moveX : 0 < dx) (moveY : 0 < dy) :
    flow lx (1/(dx : ℝ)) (ly/lx*((dx : ℝ)/dy)) =
      flow ly (1/(dy : ℝ)) (lx/ly*((dy : ℝ)/dx)) := by
  sorry

end PoissonBlocks
