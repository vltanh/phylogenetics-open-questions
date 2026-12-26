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


/-! Independent challenge statements. Intentional placeholders occur only here. -/

namespace ProjectionFailureChallenge

open ProjectionFailure

/-- Coordinate geodesic validity. -/
theorem geo_valid (p q : Point) (hp : Valid p) (hq : Valid q)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : Valid (geo p q s) := by
  sorry

/-- Equation (3), first identity. -/
theorem geo_distance_left (p q : Point) (s : ℝ) :
    sqDist p (geo p q s) = s ^ 2 * sqDist p q := by
  sorry

/-- Equation (3), second identity. -/
theorem geo_distance_right (p q : Point) (s : ℝ) :
    sqDist (geo p q s) q = (1 - s) ^ 2 * sqDist p q := by
  sorry

/-- Equation (5), permitted initializations. -/
theorem stem_on_perimeter (R q : ℝ) (hq : OnStem R q) :
    OnPerimeter R (stem R q) := by
  sorry

/-- Theorem 1, exact candidate selection. -/
theorem greedy_next_iff (R q s : ℝ) (hq : OnStem R q)
    (hs : 0 < s) (hs1 : s ≤ 1) (y : Point) :
    GreedyNext R (stem R q) s y ↔ y = stem R ((1 - s) * q) := by
  sorry

/-- Theorem 1, explicit trajectory. -/
theorem run_formula (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    x n = stem R (q / ((n : ℝ) + 1)) := by
  sorry

/-- Theorem 1, squared distance identity. -/
theorem run_distance (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    sqDist (x n) (vertex R 0) =
      coefficient R * q ^ 2 / ((n : ℝ) + 1) ^ 2 := by
  sorry

/-- Theorem 1, actual convergence to the wrong limit. -/
theorem run_converges (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) :
    ConvergesSquared x (vertex R 0) := by
  sorry

/-- Theorems 1 and 4, every-iteration error bound. -/
theorem run_error_lower_bound (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    R ^ 2 + 1 ≤ sqDist (target R) (x n) := by
  sorry

/-- Lemma 2, witness in the precise Frechet locus. -/
theorem midpoint_in_locus (R : ℝ) : InLocus R (midpoint R) := by
  sorry

/-- Lemma 3, interior mean characterization. -/
theorem mean_page_zero (R : ℝ) (w : Fin 3 → ℝ) (hw : IsWeights w)
    (u r : ℝ) (hr : 0 < r) (hm : IsMean R w ⟨u, r, 0⟩) :
    u = R * (w 1 + w 2) ∧ r = 1 - (R ^ 2 + 1) * (w 1 + w 2) := by
  sorry

/-- Theorem 4, exact global projection. -/
theorem midpoint_is_projection (R : ℝ) (hR : 2 ≤ R) :
    IsProjection R (midpoint R) := by
  sorry

/-- Theorem 4, optimum value. -/
theorem target_midpoint_distance (R : ℝ) :
    sqDist (target R) (midpoint R) = 4 := by
  sorry

/-- Theorem 4, bad limit value. -/
theorem target_vertex_distance (R : ℝ) :
    sqDist (target R) (vertex R 0) = R ^ 2 + 1 := by
  sorry

/-- Theorem 4, no constant approximation ratio. -/
theorem arbitrarily_bad_projection (K : ℝ) (hK : 0 ≤ K) :
    ∃ R : ℝ, 2 ≤ R ∧
      GreedyRun R (fun _ => vertex R 0) ∧
      IsProjection R (midpoint R) ∧
      K * sqDist (target R) (midpoint R) < sqDist (target R) (vertex R 0) := by
  sorry

end ProjectionFailureChallenge
