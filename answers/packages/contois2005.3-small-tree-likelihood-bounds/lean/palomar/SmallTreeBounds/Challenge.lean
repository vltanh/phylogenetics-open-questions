import Mathlib

noncomputable section

open scoped BigOperators

namespace SmallTreeBoundsChallenge

def openCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 < x i ∧ x i < 1}

def halfClosedCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 < x i ∧ x i ≤ 1}

def closedCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

def localMaxOn {d : ℕ} (strict : Bool) (f : (Fin d → ℝ) → ℝ)
    (domain : Set (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  x ∈ domain ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ y ∈ domain, y ≠ x → dist y x < ε →
      if strict then f y < f x else f y ≤ f x

abbrev PatternPolynomials (d h : ℕ) := Fin h → MvPolynomial (Fin d) ℝ

def probabilityAt {d h : ℕ} (p : PatternPolynomials d h) (x : Fin d → ℝ) (i : Fin h) : ℝ :=
  MvPolynomial.eval x (p i)

def polynomialLikelihood {d h : ℕ} (p : PatternPolynomials d h) (u : Fin h → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin h, probabilityAt p x i ^ u i

abbrev Fidelity := Fin 3 → ℝ
abbrev Counts := Fin 4 → ℕ

def tripodMoments (t : Fidelity) : Fin 3 → ℝ :=
  ![t 0 * t 1, t 0 * t 2, t 1 * t 2]

def empiricalMoments (u : Counts) : Fin 3 → ℝ :=
  let a : ℝ := u 0
  let b : ℝ := u 1
  let c : ℝ := u 2
  let d : ℝ := u 3
  let n := a + b + c + d
  ![(a+b-c-d)/n, (a-b+c-d)/n, (a-b-c+d)/n]

def foldedLaw (q : Fin 3 → ℝ) : Fin 4 → ℝ :=
  let a := q 0
  let b := q 1
  let c := q 2
  ![(1+a+b+c)/4, (1+a-b-c)/4, (1-a+b-c)/4, (1-a-b+c)/4]

def tripodScore (u : Counts) (t : Fidelity) : ℝ :=
  ∏ i : Fin 4, foldedLaw (tripodMoments t) i ^ u i

def isGlobalFit (u : Counts) (t : Fidelity) : Prop :=
  t ∈ closedCube 3 ∧ ∀ w ∈ closedCube 3, tripodScore u w ≤ tripodScore u t

def optimalSortedMoments (a b c : ℝ) : Fin 3 → ℝ :=
  if 0 < b then ![max a (b*c), b, c] else ![0, 0, max 0 c]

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

end SmallTreeBoundsChallenge
