import Mathlib

noncomputable section

open scoped BigOperators

namespace SmallTreeBounds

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

end SmallTreeBounds
