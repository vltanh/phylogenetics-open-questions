import SmallTreeBounds.Challenge

noncomputable section

open scoped BigOperators

namespace SmallTreeBoundsSolution
open SmallTreeBoundsChallenge

/-- Degree-proportional bound on an open face, after fixing the other coordinates. -/
theorem open_face_bound {d h : ℕ} (hd : 0 < d) (p : PatternPolynomials d h)
    (u : Fin h → ℕ)
    (positive : ∀ x ∈ openCube d, ∀ i, 0 < u i → 0 < probabilityAt p x i) :
    let maxima := {x | localMaxOn true (polynomialLikelihood p u) (openCube d) x}
    let H := ∑ i : Fin h, if 0 < u i then (p i).totalDegree else 0
    maxima.Finite ∧ maxima.ncard ≤ H ^ d := by
  sorry

/-- Count-independent strict-local-maximum bound for the finite physical cube. -/
theorem polynomial_cube_bound {d h D : ℕ} (p : PatternPolynomials d h)
    (degree : ∀ i, (p i).totalDegree ≤ D) (u : Fin h → ℕ)
    (nonnegative : ∀ x ∈ halfClosedCube d, ∀ i, 0 ≤ probabilityAt p x i)
    (positive : ∀ x ∈ openCube d, ∀ i, 0 < u i → 0 < probabilityAt p x i) :
    let maxima := {x | localMaxOn true (polynomialLikelihood p u) (halfClosedCube d) x}
    maxima.Finite ∧ maxima.ncard ≤ (1 + D * h) ^ d := by
  sorry

/-- Sorted pair-moment formula for all closed-tripod optimizers. -/
theorem tripod_fit_formula (u : Counts) (hn : 0 < ∑ i : Fin 4, u i)
    (σ : Equiv.Perm (Fin 3))
    (h01 : empiricalMoments u (σ 0) ≤ empiricalMoments u (σ 1))
    (h12 : empiricalMoments u (σ 1) ≤ empiricalMoments u (σ 2)) :
    (∃ t : Fidelity, isGlobalFit u t) ∧
    ∀ t : Fidelity, isGlobalFit u t ↔
      t ∈ closedCube 3 ∧
      (fun i => tripodMoments t (σ i)) =
        optimalSortedMoments (empiricalMoments u (σ 0))
          (empiricalMoments u (σ 1)) (empiricalMoments u (σ 2)) := by
  sorry

/-- The unique finite local fit exists exactly when the middle pair moment is positive. -/
theorem tripod_finite_maxima (u : Counts) (hn : 0 < ∑ i : Fin 4, u i)
    (σ : Equiv.Perm (Fin 3))
    (h01 : empiricalMoments u (σ 0) ≤ empiricalMoments u (σ 1))
    (h12 : empiricalMoments u (σ 1) ≤ empiricalMoments u (σ 2)) :
    ((∃! t : Fidelity, localMaxOn false (tripodScore u) (halfClosedCube 3) t) ↔
      0 < empiricalMoments u (σ 1)) ∧
    (∀ t : Fidelity, localMaxOn false (tripodScore u) (halfClosedCube 3) t →
      isGlobalFit u t) := by
  sorry

end SmallTreeBoundsSolution
