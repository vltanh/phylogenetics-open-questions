import Mathlib

/-!
Definitions for the source-reviewed, uncompiled draft.
The generic measure transfer explicitly exposes classical Gaussian inputs.
No claim of a Lean implementation of Borell's theorem is made.
-/

open MeasureTheory Set
open scoped BigOperators

namespace UltrametricGaussian

/-- The relaxed three-point ultrametric locus: the largest value is repeated. -/
def ThreePoint (x y z : ℝ) : Prop :=
  (x = y ∧ z ≤ x) ∨ (x = z ∧ y ≤ x) ∨ (y = z ∧ x ≤ y)

/-- The same locus in two contrast coordinates. -/
def ContrastRays (x y : ℝ) : Prop :=
  (x ≤ 0 ∧ y = 0) ∨ (x = 0 ∧ y ≤ 0) ∨ (x = y ∧ 0 ≤ x)

/-- Standard deviations a,b,c correspond to differences x-y,x-z,y-z. -/
def gapScore (x y z a b c : ℝ) : ℝ :=
  max 0 (max (min ((x-y)/a) ((x-z)/b))
    (max (min ((y-x)/a) ((y-z)/c)) (min ((z-x)/b) ((z-y)/c))))

def exceed1 (x y z a b r : ℝ) : Prop := r*a < x-y ∧ r*b < x-z
def exceed2 (x y z a c r : ℝ) : Prop := r*a < y-x ∧ r*c < y-z
def exceed3 (x y z b c r : ℝ) : Prop := r*b < z-x ∧ r*c < z-y

/-- Inverse-covariance quadratic form for a 2 by 2 covariance. -/
def qnorm (a b c x y : ℝ) : ℝ :=
  (c*x^2 - 2*b*x*y + a*y^2)/(a*c-b^2)

def clamp (s : ℝ) : ℝ := max 0 s

/-- A family of affine inequalities with unit outward normals. -/
def outsideCell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} (n : I → E) (b : I → ℝ) : Set E :=
  {z | ∃ i, b i ≤ inner ℝ (n i) z}

/-- Finite-cell transfer uses the real-valued measure of explicit measurable events. -/
def boundedPValue (beta envelope : ℝ) : ℝ := min 1 (beta + envelope)

end UltrametricGaussian
