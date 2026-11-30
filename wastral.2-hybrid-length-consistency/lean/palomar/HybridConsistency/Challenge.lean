module

public import Mathlib

@[expose] public section

namespace HybridConsistency

open scoped BigOperators

/-- Laplace mass for a rate-one merger before a finite interval ends.
`k = 1 + 2 * lambda` and `u = exp (-k * intervalLength)`. -/
def pairLap (k u : ℝ) : ℝ := (1 - u) / k

/-- Three root lineages: the remaining two singleton lineages merge first
with probability 1/3; otherwise the last waiting interval is counted twice. -/
def threeLap (k : ℝ) : ℝ :=
  (3 / (k + 2)) * (1 / 3 + (2 / 3) * (1 / k))

/-- Four root lineages; this is the mass summed over all three quartets. -/
def fourLap (k : ℝ) : ℝ := (6 / (2 * k + 4)) * threeLap k

def balancedAlt (k u v : ℝ) : ℝ := u * v * fourLap k / 3

def balancedTrue (k u v : ℝ) : ℝ :=
  pairLap k u * pairLap k v +
  pairLap k u * v * threeLap k +
  u * pairLap k v * threeLap k + balancedAlt k u v

/-- `v = exp (-(k+2)*y)` integrates the intermediate three-lineage
population of a rooted caterpillar. -/
def caterpillarAlt (k u v : ℝ) : ℝ :=
  u * ((1 - v) / (k + 2) * threeLap k + v * fourLap k / 3)

def caterpillarTrue (k u v : ℝ) : ℝ :=
  pairLap k u * threeLap k + caterpillarAlt k u v

def signalMass (k z : ℝ) : ℝ := (1 - z) / k ^ 2
def discordantMass (k z : ℝ) : ℝ := z / (k * (k + 2))
def totalMass (k z : ℝ) : ℝ := signalMass k z + 3 * discordantMass k z

/-- The three true-topology Laplace masses, with topology 0 the species quartet. -/
def masses (k z g : ℝ) : Fin 3 → ℝ :=
  ![g * (signalMass k z + discordantMass k z),
    g * discordantMass k z, g * discordantMass k z]

def mscMasses (theta : ℝ) : Fin 3 → ℝ :=
  ![(1 + 2 * theta) / 3, (1 - theta) / 3, (1 - theta) / 3]

def mscContrast (f : ℝ) : ℝ := 1 - Real.exp (-f)

def tiltOdds (k f : ℝ) : ℝ := (k + 2) / k * (Real.exp (k * f) - 1)
def tiltContrast (k f : ℝ) : ℝ := tiltOdds k f / (tiltOdds k f + 3)

/-- Conditional probability of reporting output i from true quartet j.
The reported support is the same conditional probability. -/
def channel (a : ℝ) (p : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then a else 0) + (1 - a) * p i

def calibratedScore (m : Fin 3 → ℝ) (a : ℝ) (p : Fin 3 → ℝ)
    (i : Fin 3) : ℝ := ∑ j, m j * (channel a p i j) ^ 2

def channelSlope (a p q : ℝ) : ℝ :=
  a ^ 2 + (2 / 3) * a * (1 - a) * (2 * p + q)

def channelIntercept (a p q : ℝ) : ℝ :=
  (p - q) * ((2 / 3) * a * (1 - a) + (1 - a) ^ 2 * (p + q))

def channelGap (a p q theta : ℝ) : ℝ :=
  channelSlope a p q * theta + channelIntercept a p q

def mixtureGap {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta : ℝ) : ℝ :=
  ∑ h, w h * channelGap (a h) (p h) (q h) theta

def biasVector : Fin 3 → ℝ := ![0, 2 / 3, 1 / 3]

def rescueSupport : Fin 3 → ℝ :=
  calibratedScore (mscMasses (1 / 2)) (1 / 2) biasVector
def rescueHybrid : Fin 3 → ℝ :=
  calibratedScore (masses 3 (1 / 8) (1 / 2)) (1 / 2) biasVector

def correlatedSupport (i : Fin 3) : ℝ :=
  (2 / 3) * calibratedScore (mscMasses (1 / 2)) 1 biasVector i +
  (1 / 3) * calibratedScore (mscMasses (1 / 2)) 0 biasVector i

def correlatedHybrid (i : Fin 3) : ℝ :=
  (2 / 3) * calibratedScore (masses 5 (1 / 32) (1 / 4)) 1 biasVector i +
  (1 / 3) * calibratedScore (masses 3 (1 / 8) (1 / 2)) 0 biasVector i

/-- The literal full-quartet objective on a finite coordinate set. Tree
families enter through their injective map to displayed-quartet assignments. -/
def totalScore {Q : Type*} [Fintype Q] (scores : Q → Fin 3 → ℝ)
    (assignment : Q → Fin 3) : ℝ := ∑ q, scores q (assignment q)

end HybridConsistency

namespace HybridConsistencyChallenge

open HybridConsistency
open scoped BigOperators

theorem three_lineage_laplace (k : ℝ) (hk : 0 < k) :
    threeLap k = 1 / k := by
  sorry

theorem four_lineage_laplace (k : ℝ) (hk : 0 < k) :
    fourLap k = 3 / (k * (k + 2)) := by
  sorry

theorem balanced_history_formula (k u v : ℝ) (hk : 0 < k) :
    balancedTrue k u v = signalMass k (u * v) + discordantMass k (u * v) ∧
    balancedAlt k u v = discordantMass k (u * v) := by
  sorry

theorem caterpillar_history_formula (k u v : ℝ) (hk : 0 < k) :
    caterpillarTrue k u v = signalMass k u + discordantMass k u ∧
    caterpillarAlt k u v = discordantMass k u := by
  sorry

theorem mass_positive (k z : ℝ) (hk : 0 < k) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < discordantMass k z ∧ 0 ≤ signalMass k z ∧ 0 < totalMass k z := by
  sorry

theorem normalized_mass_formula (k z g : ℝ) (hZ : totalMass k z ≠ 0) :
    masses k z g = fun i =>
      (g * totalMass k z) * mscMasses (signalMass k z / totalMass k z) i := by
  sorry

theorem exponential_power_bound (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    k * (Real.exp f - 1) ≤ Real.exp (k * f) - 1 := by
  sorry

theorem tilt_odds_dominates (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    3 * (Real.exp f - 1) ≤ tiltOdds k f := by
  sorry

theorem tilt_contrast_dominates (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    mscContrast f ≤ tiltContrast k f := by
  sorry

theorem tilt_contrast_strict (k f : ℝ) (hk : 1 < k) (hf : 0 < f) :
    mscContrast f < tiltContrast k f := by
  sorry

theorem contrast_from_mass (k f : ℝ) (hk : 0 < k) (hf : 0 ≤ f) :
    signalMass k (Real.exp (-(k * f))) /
      totalMass k (Real.exp (-(k * f))) = tiltContrast k f := by
  sorry

theorem channel_is_probability (a : ℝ) (p : Fin 3 → ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (j : Fin 3) :
    (∀ i, 0 ≤ channel a p i j ∧ channel a p i j ≤ 1) ∧
    ∑ i, channel a p i j = 1 := by
  sorry

theorem calibrated_gap_formula (a theta : ℝ) (p : Fin 3 → ℝ) :
    calibratedScore (mscMasses theta) a p 0 -
      calibratedScore (mscMasses theta) a p 1 =
      channelGap a (p 0) (p 1) theta ∧
    calibratedScore (mscMasses theta) a p 0 -
      calibratedScore (mscMasses theta) a p 2 =
      channelGap a (p 0) (p 2) theta := by
  sorry

theorem channel_slope_nonnegative (a p q : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ channelSlope a p q := by
  sorry

theorem gap_mono (a p q theta eta : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : theta ≤ eta) :
    channelGap a p q theta ≤ channelGap a p q eta := by
  sorry

theorem hybrid_preserves_support (k f a p q : ℝ)
    (hk : 1 ≤ k) (hf : 0 ≤ f) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hgood : 0 < channelGap a p q (mscContrast f)) :
    0 < channelGap a p q (tiltContrast k f) := by
  sorry

theorem mixture_preserves_support {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f)
    (hw : ∀ h, 0 ≤ w h) (ha : ∀ h, 0 ≤ a h) (ha1 : ∀ h, a h ≤ 1)
    (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hgood : 0 < mixtureGap w a p q (mscContrast f)) :
    0 < mixtureGap w a p q (tiltContrast k f) := by
  sorry

theorem rate_mixture_preserves_support {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (w a p q : ι → ℝ) (r Z k : ρ → ℝ) (f : ℝ)
    (hf : 0 ≤ f) (hw : ∀ h, 0 ≤ w h) (ha : ∀ h, 0 ≤ a h)
    (ha1 : ∀ h, a h ≤ 1) (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hr : ∀ t, 0 ≤ r t) (hZ : ∀ t, 0 < Z t) (hk : ∀ t, 1 ≤ k t)
    (hrpos : ∃ t, 0 < r t)
    (hgood : 0 < mixtureGap w a p q (mscContrast f)) :
    0 < ∑ t, r t * Z t * mixtureGap w a p q (tiltContrast (k t) f) := by
  sorry

theorem score_scaling (m : Fin 3 → ℝ) (a c : ℝ)
    (p : Fin 3 → ℝ) (i : Fin 3) :
    calibratedScore (fun j => c * m j) a p i =
      c * calibratedScore m a p i := by
  sorry

theorem mixture_gap_linear {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta : ℝ) :
    mixtureGap w a p q theta =
      (∑ h, w h * channelSlope (a h) (p h) (q h)) * theta +
        ∑ h, w h * channelIntercept (a h) (p h) (q h) := by
  sorry

theorem hybrid_gap_formula (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 0 < k) (hf : 0 ≤ f) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 -
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 1 =
      (g * totalMass k (Real.exp (-(k * f)))) *
        channelGap a (p 0) (p 1) (tiltContrast k f) := by
  sorry

theorem hybrid_gap_formula_second (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 0 < k) (hf : 0 ≤ f) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 -
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 2 =
      (g * totalMass k (Real.exp (-(k * f)))) *
        channelGap a (p 0) (p 2) (tiltContrast k f) := by
  sorry

theorem actual_hybrid_preserves_support (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 1 ≤ k) (hf : 0 ≤ f) (hg : 0 < g)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hs1 : calibratedScore (mscMasses (mscContrast f)) a p 1 <
      calibratedScore (mscMasses (mscContrast f)) a p 0)
    (hs2 : calibratedScore (mscMasses (mscContrast f)) a p 2 <
      calibratedScore (mscMasses (mscContrast f)) a p 0) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 1 <
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 ∧
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 2 <
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 := by
  sorry

theorem affine_threshold (C D theta : ℝ) (hC : 0 < C) :
    0 < C * theta + D ↔ -D / C < theta := by
  sorry

theorem affine_zero_slope (C D theta : ℝ) (hC : C = 0) :
    0 < C * theta + D ↔ 0 < D := by
  sorry

theorem exact_threshold (a p q theta : ℝ) (hC : 0 < channelSlope a p q) :
    0 < channelGap a p q theta ↔
      -channelIntercept a p q / channelSlope a p q < theta := by
  sorry

theorem zero_slope_threshold (a p q theta : ℝ) (hC : channelSlope a p q = 0) :
    0 < channelGap a p q theta ↔ 0 < channelIntercept a p q := by
  sorry

theorem exp_neg_nat_log_two (n : ℕ) :
    Real.exp (-((n : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ n := by
  sorry

theorem exact_example_parameters :
    mscContrast (Real.log 2) = 1 / 2 ∧
    Real.exp (-(3 * Real.log 2)) = 1 / 8 ∧
    Real.exp (-(5 * Real.log 2)) = 1 / 32 ∧
    Real.exp (-(Real.log 2)) = 1 / 2 ∧
    Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
  sorry

theorem strict_rescue_example :
    rescueSupport = ![(1 / 6 : ℝ), 5 / 24, 7 / 72] ∧
    rescueHybrid = ![(19 / 1440 : ℝ), 239 / 25920, 89 / 25920] ∧
    rescueSupport 0 < rescueSupport 1 ∧
    rescueHybrid 1 < rescueHybrid 0 ∧ rescueHybrid 2 < rescueHybrid 0 := by
  sorry

theorem correlated_rate_reversal :
    correlatedSupport = ![(4 / 9 : ℝ), 7 / 27, 4 / 27] ∧
    correlatedHybrid = ![(37 / 5600 : ℝ), 5009 / 544320, 1313 / 544320] ∧
    correlatedSupport 1 < correlatedSupport 0 ∧
    correlatedSupport 2 < correlatedSupport 0 ∧
    correlatedHybrid 0 < correlatedHybrid 1 ∧
    correlatedHybrid 2 < correlatedHybrid 1 ∧
    correlatedHybrid 0 - correlatedHybrid 1 = -1009 / 388800 := by
  sorry

theorem finite_assignment_optimal {Q : Type*} [Fintype Q]
    (scores : Q → Fin 3 → ℝ) (truth other : Q → Fin 3)
    (hgap : ∀ q i, i ≠ truth q → scores q i < scores q (truth q))
    (hne : other ≠ truth) : totalScore scores other < totalScore scores truth := by
  sorry

theorem finite_tree_family_optimal {Q T : Type*} [Fintype Q]
    (quartets : T → Q → Fin 3) (hinj : Function.Injective quartets)
    (scores : Q → Fin 3 → ℝ) (truth other : T)
    (hgap : ∀ q i, i ≠ quartets truth q → scores q i < scores q (quartets truth q))
    (hne : other ≠ truth) :
    totalScore scores (quartets other) < totalScore scores (quartets truth) := by
  sorry

theorem margin_stability (s0 s1 e0 e1 margin eps : ℝ)
    (hmargin : margin ≤ s0 - s1) (he0 : |e0 - s0| ≤ eps)
    (he1 : |e1 - s1| ≤ eps) (hsmall : 2 * eps < margin) : e1 < e0 := by
  sorry

end HybridConsistencyChallenge
