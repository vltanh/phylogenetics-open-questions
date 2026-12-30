module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

def overlay (neutral capture : ℝ) : ℝ := capture + (1 - capture) * neutral

def captureProbability (a x : ℝ) : ℝ := Real.exp (-a * |x|)

def concordance (p a x : ℝ) : ℝ := overlay p (captureProbability a x)

def covarianceAfterCapture (p K x y xy : ℝ) : ℝ :=
  (1 - x - y + xy) * K + (1 - p) ^ 2 * (xy - x * y)

def neutralMass (p joint : ℝ) : Bool × Bool → ℝ
  | (false, false) => 1 - 2 * p + joint
  | (false, true) => p - joint
  | (true, false) => p - joint
  | (true, true) => joint

def captureMass (x y joint : ℝ) : Bool × Bool → ℝ
  | (false, false) => 1 - x - y + joint
  | (false, true) => y - joint
  | (true, false) => x - joint
  | (true, true) => joint

def twoSiteConcordance (p joint x y xy : ℝ) : ℝ :=
  ∑ u : Bool × Bool, ∑ v : Bool × Bool,
    if (u.1 || v.1) && (u.2 || v.2)
    then neutralMass p joint u * captureMass x y xy v else 0

def stationaryP (β δ : ℝ) : ℝ := δ / (β + δ)

def boundaryConcordance (β δ z : ℝ) (i : Bool) : ℝ :=
  stationaryP β δ + ((if i then 1 else 0) - stationaryP β δ) * Real.exp (-(β + δ) * z)

def markovTransform (a β δ z : ℝ) (i : Bool) : ℝ :=
  a / (a + z) * (1 - z * stationaryP β δ / (β + z)) -
    z / (β + z) * (a * ((if i then 1 else 0) - stationaryP β δ) / (a + z + β + δ))

def oneSideMean (a β δ : ℝ) (i : Bool) : ℝ :=
  1 / a + (stationaryP β δ +
    ((if i then 1 else 0) - stationaryP β δ) * a / (a + β + δ)) / β

end SweepTracts
