import Mathlib

noncomputable section

/-! Explicit coordinates for the metric induced on 3 x 3 correlation matrices.
The geometric background is the Gauss equation, not a new axiom in this project.
All quantities appearing in the statements below are rational scalar expressions.
-/

namespace WaldCurvature

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def correlation (x : V) : M :=
  !![1, x 0, x 1; x 0, 1, x 2; x 1, x 2, 1]

def delta (x : V) : ℝ :=
  1 + 2 * x 0 * x 1 * x 2 - (x 0)^2 - (x 1)^2 - (x 2)^2

def inverseCorrelation (x : V) : M :=
  (delta x)⁻¹ •
    !![1 - (x 2)^2, x 1 * x 2 - x 0, x 0 * x 2 - x 1;
       x 1 * x 2 - x 0, 1 - (x 1)^2, x 0 * x 1 - x 2;
       x 0 * x 2 - x 1, x 0 * x 1 - x 2, 1 - (x 0)^2]

def squaredCoordinates (x : V) : V := fun i => (x i)^2
def tangent (u : V) : M := !![0, u 0, u 1; u 0, 0, u 2; u 1, u 2, 0]
def diagonal (A : M) : V := fun i => A i i
def dot (u v : V) : ℝ := ∑ i, u i * v i
def squareNorm (u : V) : ℝ := ∑ i, (u i)^2

def metric (x u v : V) : ℝ :=
  Matrix.trace (inverseCorrelation x * tangent u * inverseCorrelation x * tangent v)

def normalPair (x u v : V) : V :=
  diagonal (tangent u * inverseCorrelation x * tangent v)

def normalInner (x a b : V) : ℝ :=
  dot a ((inverseCorrelation (squaredCoordinates x)).mulVec b)

/-- Gauss numerator R(U,V,V,U), for the convention in which spheres have positive curvature. -/
def curvatureNumerator (x u v : V) : ℝ :=
  let C := inverseCorrelation x * tangent u * inverseCorrelation x * tangent v -
    inverseCorrelation x * tangent v * inverseCorrelation x * tangent u
  Matrix.trace (C * C) / 4 +
    normalInner x (normalPair x u u) (normalPair x v v) -
    normalInner x (normalPair x u v) (normalPair x u v)

def gram (x u v : V) : ℝ :=
  metric x u u * metric x v v - (metric x u v)^2

def wedge (u v : V) : V :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0,
    u 1 * v 2 - u 2 * v 1]

def e (i : Fin 3) : V := fun j => if i = j then 1 else 0

/-- Polarization in the basis e0∧e1, e0∧e2, e1∧e2. -/
def bivectorMatrix (f : V → V → ℝ) : M :=
  let a := f (e 0) (e 1)
  let b := f (e 0) (e 2)
  let c := f (e 1) (e 2)
  let d := (f (e 0) (e 1 + e 2) - a - b) / 2
  let h := (f (e 0 - e 2) (e 1) - a - c) / 2
  let j := (f (e 0 + e 1) (e 2) - b - c) / 2
  !![a, d, h; d, b, j; h, j, c]

def curvatureMatrix (x : V) : M := bivectorMatrix (curvatureNumerator x)
def gramMatrix (x : V) : M := bivectorMatrix (gram x)
def quadratic (A : M) (w : V) : ℝ := ∑ i, ∑ j, A i j * (w i * w j)
def scalarIdentity (a : ℝ) : M := fun i j => if i = j then a else 0
def entryMass (A : M) : ℝ := ∑ i, ∑ j, |A i j|

def tensorError (x : V) : ℝ :=
  entryMass (curvatureMatrix x - scalarIdentity (1/2)) +
  entryMass (gramMatrix x - scalarIdentity 4)

/-- Nonzero bivectors parameterize all tangent two-planes in dimension three. -/
def sectional (x w : V) : ℝ :=
  quadratic (curvatureMatrix x) w / quadratic (gramMatrix x) w

def transmissions (a : V) : V := ![a 0 * a 1, a 0 * a 2, a 1 * a 2]
def transmissionJacobian (a : V) : M :=
  !![a 1, a 0, 0; a 2, 0, a 0; 0, a 2, a 1]

def pathCoordinates (a b : ℝ) : V := ![a, a*b, b]
def pathDirectionA (b : ℝ) : V := ![1,b,0]
def pathDirectionB (a : ℝ) : V := ![0,a,1]
def edgeMetric (a : ℝ) : ℝ := 2*(1+a^2)/(1-a^2)^2

def equicorrelation (r : ℝ) : V := fun _ => r
def lowerCurvature (r : ℝ) : ℝ :=
  -(32*r^4 + 35*r^3 + 25*r^2 + 5*r - 1) /
    (8 * (r+1)^3 * (2*r^2+1))
def upperCurvature (r : ℝ) : ℝ :=
  (r-1) * (2*r^2-1) * (4*r^2+7*r+1) /
    (8 * (r+1)^2 * (2*r^2+1)^2)

def axisPart (w : V) : ℝ := (w 0 - w 1 + w 2)^2 / 3
def transversePart (w : V) : ℝ :=
  ((w 0 + w 1)^2 + (w 1 + w 2)^2 + (w 0 - w 2)^2) / 3

def axisGram (r : ℝ) : ℝ :=
  4 * (r+1)^2 / ((r-1)^4 * (2*r+1)^2)
def transverseGram (r : ℝ) : ℝ :=
  4 * (r+1) * (2*r^2+1) / ((r-1)^4 * (2*r+1)^3)

end WaldCurvature

open Filter
open scoped Topology
namespace WaldCurvatureChallenge
open WaldCurvature

theorem inverse_certificate (x : V) (h : delta x ≠ 0) :
    correlation x * inverseCorrelation x = 1 ∧
    inverseCorrelation x * correlation x = 1 := by
  sorry

theorem transmission_jacobian_det (a : V) :
    (transmissionJacobian a).det = -2 * a 0 * a 1 * a 2 := by
  sorry

theorem transmission_square_inverse (a : V)
    (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    (transmissions a) 0 * (transmissions a) 1 / (transmissions a) 2 = (a 0)^2 ∧
    (transmissions a) 0 * (transmissions a) 2 / (transmissions a) 1 = (a 1)^2 ∧
    (transmissions a) 1 * (transmissions a) 2 / (transmissions a) 0 = (a 2)^2 := by
  sorry

theorem numerator_wedge (x u v : V) :
    curvatureNumerator x u v = quadratic (curvatureMatrix x) (wedge u v) := by
  sorry

theorem gram_wedge (x u v : V) :
    gram x u v = quadratic (gramMatrix x) (wedge u v) := by
  sorry

theorem every_bivector_simple (w : V) : ∃ u v : V, wedge u v = w := by
  sorry

theorem tensors_at_independence :
    curvatureMatrix 0 = scalarIdentity (1/2) ∧
    gramMatrix 0 = scalarIdentity 4 := by
  sorry

theorem eighth_at_independence (w : V) (hw : 0 < squareNorm w) :
    sectional 0 w = 1/8 := by
  sorry

theorem uniform_eighth_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < quadratic (gramMatrix x) w ∧ |sectional x w - 1/8| < ε := by
  sorry

theorem eventually_positive_bounded :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < sectional x w ∧ sectional x w < 1/4 := by
  sorry

theorem equicorrelation_tensors (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (w : V) :
    quadratic (gramMatrix (equicorrelation r)) w =
      axisGram r * axisPart w + transverseGram r * transversePart w ∧
    quadratic (curvatureMatrix (equicorrelation r)) w =
      lowerCurvature r * axisGram r * axisPart w +
      upperCurvature r * transverseGram r * transversePart w := by
  sorry

theorem curvature_gap (r : ℝ) (hr : 0 ≤ r) :
    upperCurvature r - lowerCurvature r =
      3*r*(2*r+1)*(3*r^4+2*r^3+2*r^2+1) /
        (2*(r+1)^3*(2*r^2+1)^2) := by
  sorry

theorem equicorrelation_extrema (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (w : V) (hw : 0 < squareNorm w) :
    lowerCurvature r ≤ sectional (equicorrelation r) w ∧
    sectional (equicorrelation r) w ≤ upperCurvature r := by
  sorry

theorem extrema_attained (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    sectional (equicorrelation r) ![1,-1,1] = lowerCurvature r ∧
    sectional (equicorrelation r) ![1,1,0] = upperCurvature r := by
  sorry

theorem extrema_limits :
    Filter.Tendsto lowerCurvature (nhds 0) (nhds (1/8)) ∧
    Filter.Tendsto upperCurvature (nhds 0) (nhds (1/8)) := by
  sorry

theorem path_metric_separates (a b : ℝ) (ha : a^2 ≠ 1) (hb : b^2 ≠ 1) :
    metric (pathCoordinates a b) (pathDirectionA b) (pathDirectionA b) = edgeMetric a ∧
    metric (pathCoordinates a b) (pathDirectionA b) (pathDirectionB a) = 0 ∧
    metric (pathCoordinates a b) (pathDirectionB a) (pathDirectionB a) = edgeMetric b := by
  sorry
end WaldCurvatureChallenge
