import Mathlib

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

namespace SweepTractsChallenge

open SweepTracts

theorem concordance_profile (p q a x : ℝ) (hp : 0 ≤ p ∧ p < 1)
    (hq : p < q ∧ q < 1) (ha : 0 < a) :
    q ≤ concordance p a x ↔ |x| ≤ Real.log ((1 - p) / (q - p)) / a := by
  sorry

theorem overlay_covariance (p joint x y xy : ℝ) :
    twoSiteConcordance p joint x y xy - overlay p x * overlay p y =
      covarianceAfterCapture p (joint - p ^ 2) x y xy := by
  sorry

theorem integrated_concordance_gain (p a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, (concordance p a x - p)) = 2 * (1 - p) / a := by
  sorry

theorem one_sided_mean_addition {I J : Type} [Fintype I] [Fintype J]
    (captureWeight : I → ℝ) (neutralWeight : J → ℝ) (reach : I → ℝ)
    (residual : I → J → ℝ) (μ : ℝ)
    (hc : (∑ i, captureWeight i) = 1) (hn : (∑ j, neutralWeight j) = 1)
    (hstationary : ∀ i, (∑ j, neutralWeight j * residual i j) = μ) :
    (∑ i, ∑ j, captureWeight i * neutralWeight j * (reach i + residual i j)) =
      (∑ i, captureWeight i * reach i) + μ := by
  sorry

theorem exponential_core_transform (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z) :
    (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        a ^ 2 * Real.exp (-(a + z) * (x + y))) = (a / (a + z)) ^ 2 := by
  sorry

theorem markov_capture_transform (a β δ z : ℝ) (i : Bool)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hz : 0 ≤ z) :
    (∫ t in Set.Ioi (0 : ℝ),
        a * Real.exp (-(a + z) * t) * (1 - z / (β + z) * boundaryConcordance β δ t i)) =
      markovTransform a β δ z i := by
  sorry

theorem concordant_conditional_gain (a β δ : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) :
    2 * oneSideMean a β δ true - 2 / β = 2 * (β + δ) / (a * (a + β + δ)) := by
  sorry

end SweepTractsChallenge
