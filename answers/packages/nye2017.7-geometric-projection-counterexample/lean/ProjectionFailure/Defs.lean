import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
Coordinate definitions for the three-page Euclidean open book.  Radius-zero
representatives have distance zero independently of their page tag.  All
optimization and convergence statements below are therefore on the geometric
quotient, without requiring a quotient type in the implementation.
-/

noncomputable section

namespace ProjectionFailure

structure Point where
  horizontal : ℝ
  radius : ℝ
  page : Fin 3

def Valid (p : Point) : Prop := 0 ≤ p.radius

def sqDist (p q : Point) : ℝ :=
  (p.horizontal - q.horizontal) ^ 2 +
    if p.page = q.page then (p.radius - q.radius) ^ 2
    else (p.radius + q.radius) ^ 2

/-- The actual constant-speed open-book geodesic, not an assumed oracle. -/
def geo (p q : Point) (s : ℝ) : Point :=
  let h := (1 - s) * p.horizontal + s * q.horizontal
  if p.page = q.page then
    ⟨h, (1 - s) * p.radius + s * q.radius, p.page⟩
  else
    let r := (1 - s) * p.radius - s * q.radius
    if 0 ≤ r then ⟨h, r, p.page⟩ else ⟨h, -r, q.page⟩

def vertex (R : ℝ) (i : Fin 3) : Point :=
  if i = 0 then ⟨0, 1, 0⟩ else ⟨R, R ^ 2, i⟩

def target (R : ℝ) : Point := ⟨R, 2, 0⟩
def midpoint (R : ℝ) : Point := ⟨R, 0, 0⟩
def stem (R q : ℝ) : Point := ⟨R * q, 1 - (R ^ 2 + 1) * q, 0⟩
def coefficient (R : ℝ) : ℝ := R ^ 2 + (R ^ 2 + 1) ^ 2
def errorPolynomial (R q : ℝ) : ℝ :=
  R ^ 2 + 1 + 2 * q + coefficient R * q ^ 2

/-- Valid part of the common initial geodesic stem. -/
def OnStem (R q : ℝ) : Prop := 0 ≤ q ∧ (R ^ 2 + 1) * q ≤ 1

def OnPerimeter (R : ℝ) (p : Point) : Prop :=
  ∃ (i j : Fin 3) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    p = geo (vertex R i) (vertex R j) s

def IsWeights (w : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def objective (R : ℝ) (w : Fin 3 → ℝ) (p : Point) : ℝ :=
  ∑ i, w i * sqDist p (vertex R i)

def IsMean (R : ℝ) (w : Fin 3 → ℝ) (p : Point) : Prop :=
  Valid p ∧ ∀ q, Valid q → objective R w p ≤ objective R w q

def InLocus (R : ℝ) (p : Point) : Prop :=
  ∃ w, IsWeights w ∧ IsMean R w p

def IsProjection (R : ℝ) (p : Point) : Prop :=
  InLocus R p ∧ ∀ q, InLocus R q →
    sqDist (target R) p ≤ sqDist (target R) q

/-- The paper's exact candidate selection, with arbitrary tie breaking. -/
def GreedyNext (R : ℝ) (x : Point) (s : ℝ) (y : Point) : Prop :=
  ∃ i : Fin 3, y = geo x (vertex R i) s ∧
    ∀ j : Fin 3,
      sqDist (target R) y ≤ sqDist (target R) (geo x (vertex R j) s)

/-- Algorithm 3 before its finite numerical stopping test is imposed. -/
def GreedyRun (R : ℝ) (x : ℕ → Point) : Prop :=
  ∀ n, GreedyNext R (x n) (1 / ((n : ℝ) + 2)) (x (n + 1))

def ConvergesSquared (x : ℕ → Point) (p : Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → sqDist (x n) p < ε

end ProjectionFailure
