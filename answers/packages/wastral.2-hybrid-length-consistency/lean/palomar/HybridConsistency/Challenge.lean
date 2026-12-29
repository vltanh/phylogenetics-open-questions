module

public import Mathlib

@[expose] public section

noncomputable section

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

/-- The excess pendant length is `t = (ell - L) / 2`. These density formulas
are used on `t ≥ 0`; the contrast is extended constantly to the left of `f`. -/
def pendantTail (f t : ℝ) : ℝ := 1 - Real.exp (-2 * max (t - f) 0)

def densitySignal (f t : ℝ) : ℝ := Real.exp (-t) * min t f
def densityDiscordant (f t : ℝ) : ℝ := Real.exp (-t) * pendantTail f t / 2
def densityTotal (f t : ℝ) : ℝ := densitySignal f t + 3 * densityDiscordant f t

def densityMasses (f t : ℝ) : Fin 3 → ℝ :=
  ![densitySignal f t + densityDiscordant f t,
    densityDiscordant f t, densityDiscordant f t]

def conditionalContrast (f t : ℝ) : ℝ :=
  f / (f + (3 / 2) * pendantTail f t)

noncomputable def weightedContrast (μ : MeasureTheory.Measure ℝ)
    (w h : ℝ → ℝ) : ℝ := (∫ t, w t * h t ∂μ) / (∫ t, w t ∂μ)

/-- Exact quality realizing a prescribed strict-consistency threshold for bias `(0,1,0)`. -/
def thresholdQuality (tau : ℝ) : ℝ :=
  3 / (2 + tau + Real.sqrt (1 + 7 * tau + tau ^ 2))

/-- Universal preservation across the literal calibrated reset channels.
The two gap hypotheses/conclusions are exactly the two score comparisons. -/
def ResetPreservation (theta eta : ℝ) : Prop :=
  ∀ (a : ℝ) (p : Fin 3 → ℝ), 0 ≤ a → a ≤ 1 →
    (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
    0 < channelGap a (p 0) (p 1) theta →
    0 < channelGap a (p 0) (p 2) theta →
    0 < channelGap a (p 0) (p 1) eta ∧ 0 < channelGap a (p 0) (p 2) eta

/-- The literal full-quartet objective on a finite coordinate set. Tree
families enter through their injective map to displayed-quartet assignments. -/
def totalScore {Q : Type*} [Fintype Q] (scores : Q → Fin 3 → ℝ)
    (assignment : Q → Fin 3) : ℝ := ∑ q, scores q (assignment q)

end HybridConsistency

namespace HybridConsistencyChallenge

open HybridConsistency
open MeasureTheory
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

theorem conditional_contrast_bounds (f t : ℝ) (hf : 0 < f) :
    0 < conditionalContrast f t ∧ conditionalContrast f t ≤ 1 ∧
      f / (f + 3 / 2) ≤ conditionalContrast f t := by
  sorry

theorem conditional_contrast_antitone (f : ℝ) (hf : 0 < f) :
    Antitone (conditionalContrast f) := by
  sorry

theorem short_length_contrast (f t : ℝ) (hf : 0 < f) (ht : t ≤ f) :
    conditionalContrast f t = 1 := by
  sorry

theorem density_positive (f t : ℝ) (hf : 0 < f) (ht : 0 < t) :
    0 < densitySignal f t ∧ 0 ≤ densityDiscordant f t ∧ 0 < densityTotal f t := by
  sorry

theorem density_normalization (f t : ℝ) (hf : 0 < f) :
    densityMasses f t = fun i => densityTotal f t * mscMasses (conditionalContrast f t) i := by
  sorry

theorem density_calibrated_gap (f t a : ℝ) (p : Fin 3 → ℝ) (hf : 0 < f) :
    (calibratedScore (densityMasses f t) a p 0 - calibratedScore (densityMasses f t) a p 1 =
      densityTotal f t * channelGap a (p 0) (p 1) (conditionalContrast f t)) ∧
    (calibratedScore (densityMasses f t) a p 0 - calibratedScore (densityMasses f t) a p 2 =
      densityTotal f t * channelGap a (p 0) (p 2) (conditionalContrast f t)) := by
  sorry

theorem associated_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (horder : ∀ s t, 0 ≤ (w s - w t) * (d s - d t)) :
    (∫ t, w t ∂μ) * (∫ t, d t ∂μ) ≤ ∫ t, w t * d t ∂μ := by
  sorry

theorem antitone_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (hwmono : Antitone w) (hdmono : Antitone d) :
    (∫ t, w t ∂μ) * (∫ t, d t ∂μ) ≤ ∫ t, w t * d t ∂μ := by
  sorry

theorem antitone_margin_preservation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (hwmono : Antitone w) (hdmono : Antitone d)
    (hZ : 0 < ∫ t, w t ∂μ) (hgood : 0 < ∫ t, d t ∂μ) :
    0 < ∫ t, w t * d t ∂μ := by
  sorry

theorem monotone_weight_contrast (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) (hf : 0 < f) (w : ℝ → ℝ) (hw : Integrable w μ)
    (hh : Integrable (conditionalContrast f) μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hwmono : Antitone w) (hZ : 0 < ∫ t, w t ∂μ) :
    (∫ t, conditionalContrast f t ∂μ) ≤ weightedContrast μ w (conditionalContrast f) := by
  sorry

theorem arbitrary_weight_contrast_floor (μ : Measure ℝ)
    (f : ℝ) (hf : 0 < f) (w : ℝ → ℝ) (hw : Integrable w μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hw0 : ∀ t, 0 ≤ w t) (hZ : 0 < ∫ t, w t ∂μ) :
    f / (f + 3 / 2) ≤ weightedContrast μ w (conditionalContrast f) := by
  sorry

theorem short_cutoff_contrast_one (μ : Measure ℝ) (f : ℝ) (hf : 0 < f)
    (w : ℝ → ℝ) (hZ : (∫ t, w t ∂μ) ≠ 0)
    (hsupport : ∀ t, w t ≠ 0 → t ≤ f) :
    weightedContrast μ w (conditionalContrast f) = 1 := by
  sorry

theorem affine_weighted_integral (μ : Measure ℝ) (w h : ℝ → ℝ)
    (hw : Integrable w μ) (hwh : Integrable (fun t => w t * h t) μ)
    (C D : ℝ) (hZ : (∫ t, w t ∂μ) ≠ 0) :
    (∫ t, w t * (C * h t + D) ∂μ) =
      (∫ t, w t ∂μ) * (C * weightedContrast μ w h + D) := by
  sorry

theorem monotone_length_preserves_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f a p q : ℝ) (hf : 0 < f) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (w : ℝ → ℝ)
    (hw : Integrable w μ) (hh : Integrable (conditionalContrast f) μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hwmono : Antitone w) (hZ : 0 < ∫ t, w t ∂μ)
    (hmean : (∫ t, conditionalContrast f t ∂μ) = mscContrast f)
    (hgood : 0 < channelGap a p q (mscContrast f)) :
    0 < ∫ t, w t * channelGap a p q (conditionalContrast f t) ∂μ := by
  sorry

theorem estimated_length_kernel_antitone {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (length : ℝ → Ω → ℝ)
    (hmono : ∀ z, Monotone (fun t => length t z))
    (hint : ∀ t, Integrable (fun z => Real.exp (-length t z)) ν) :
    Antitone (fun t => ∫ z, Real.exp (-length t z) ∂ν) := by
  sorry

theorem threshold_quality_realizes (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1) :
    1 / 2 < thresholdQuality tau ∧ thresholdQuality tau < 1 ∧
    0 < channelSlope (thresholdQuality tau) 0 1 ∧
    channelGap (thresholdQuality tau) 0 1 tau = 0 := by
  sorry

theorem lower_contrast_reset_reversal (theta eta : ℝ)
    (he0 : 0 ≤ eta) (het : eta < theta) (ht1 : theta < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 < channelGap a 0 1 theta ∧
      0 < channelGap a 0 0 theta ∧ channelGap a 0 1 eta < 0 := by
  sorry

theorem reset_preservation_iff (theta eta : ℝ) (ht0 : 0 < theta)
    (ht1 : theta < 1) (he0 : 0 ≤ eta) :
    ResetPreservation theta eta ↔ theta ≤ eta := by
  sorry

theorem general_contrast_mixture_preservation {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta eta : ℝ) (ht : theta ≤ eta)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hgood : 0 < mixtureGap w a p q theta) :
    0 < mixtureGap w a p q eta := by
  sorry


open MeasureTheory ProbabilityTheory Filter Topology
theorem balanced_path_order (L x y u v a b : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (hR : Monotone R)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hr : 0 ≤ R 0) :
    L + 2*A a + 2*B b + 2*R v ≤
      L + 2*A x + 2*B y + 2*R u + 2*R (u+v) := by
  sorry

theorem caterpillar_path_order (L x a t v : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (ha : a ≤ x)
    (ht : 0 ≤ t) (hb : 0 ≤ B 0) :
    L + 2*A a + 2*R v ≤ L + 2*A x + 2*B t + 2*R v := by
  sorry

theorem ordered_weight_means {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s b : Ω → ℝ) (w : Ω → ℝ → ℝ)
    (hs : Integrable (fun x => w x (s x)) μ) (hb : Integrable (fun x => w x (b x)) μ)
    (hw : ∀ᵐ x ∂μ, Antitone (w x)) (hl : ∀ᵐ x ∂μ, s x ≤ b x) :
    (∫ x, w x (b x) ∂μ) ≤ ∫ x, w x (s x) ∂μ := by
  sorry

theorem coupled_contrast (θ S B : ℝ) (hp : 0 < θ) (hu : θ ≤ 1)
    (hb : 0 < B) (hs : B ≤ S) :
    let z := θ*S + (1-θ)*B
    0 < z ∧ θ ≤ θ*S/z ∧ θ*S/z ≤ 1 ∧
    (fun i : Fin 3 => θ*S*mscMasses 1 i + (1-θ)*B*mscMasses 0 i) =
      (fun i => z * mscMasses (θ*S/z) i) := by
  sorry

theorem general_channel_margin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a p q : Ω → ℝ) (θ η Z : ℝ)
    (hlo : θ ≤ η) (hz : 0 < Z)
    (hc : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ p x ∧ 0 ≤ q x)
    (hi : Integrable (fun x => channelGap (a x) (p x) (q x) θ) μ)
    (hj : Integrable (fun x => channelGap (a x) (p x) (q x) η) μ) :
    Z * (∫ x, channelGap (a x) (p x) (q x) θ ∂μ) ≤
      ∫ x, Z * channelGap (a x) (p x) (q x) η ∂μ := by
  sorry

theorem robust_observation_gap (u v x y c d ε : ℝ)
    (hclean : d ≤ u - v) (hprob : 0 ≤ ε)
    (hfaith : 0 ≤ c) (hbad : -1 ≤ x-y)
    (hsmall : ε < c*d) :
    c*v + ε*y < c*u + ε*x := by
  sorry

theorem exchangeable_reset (u v b c r : ℝ) (hc : 0 < c) (h : v < u) :
    c*v + r*b < c*u + r*b := by
  sorry

theorem coordinate_strong_law {Ω Q T : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Q → Fin 3 → ℕ → Ω → ℝ)
    (quartets : T → Q → Fin 3) (hinj : Function.Injective quartets) (tree : T)
    (hint : ∀ q i, Integrable (X q i 0) μ)
    (hind : ∀ q i, Pairwise (Function.onFun (fun a b => IndepFun a b μ) (X q i)))
    (hid : ∀ q i n, IdentDistrib (X q i n) (X q i 0) μ μ)
    (hgap : ∀ q i, i ≠ quartets tree q →
      (∫ ω, X q i 0 ω ∂μ) < ∫ ω, X q (quartets tree q) 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t : T, t ≠ tree →
      totalScore (fun q i => (∑ l ∈ Finset.range n, X q i l ω) / n) (quartets t) <
      totalScore (fun q i => (∑ l ∈ Finset.range n, X q i l ω) / n) (quartets tree) := by
  sorry

theorem rate_calibration (f : ℝ) (hf : 0 < f) (hu : f ≤ 1/16) :
    let r := 1 + f / (2*(1-f))
    1 ≤ r ∧ (1-f)*r + f*(1/2) = 1 ∧
    (1-f)*(r-1)^2 + f*(1/2-1)^2 = f/(4*(1-f)) ∧
    f/(4*(1-f)) < f/2 ∧
    0 < (1-f)*mscContrast f - 4*f/9 := by
  sorry

theorem weighted_rate_reversal (f r : ℝ) (hf : 0 < f) (hu : f ≤ 1/16) (hr : 1 ≤ r) :
    (1-f) * (Real.exp (-4*r) * signalMass (1+2*r) (Real.exp (-(1+2*r)*f))) <
    f * (4/9 * Real.exp (-2) * totalMass 2 (Real.exp (-2*f))) := by
  sorry

theorem rate_gap_formulas (f θ k z g u v : ℝ) :
    let m := masses k z g
    let b := masses 2 u v
    let P := fun i => (1-f) * calibratedScore (mscMasses θ) 1 biasVector i +
      f * calibratedScore (mscMasses θ) 0 biasVector i
    let H := fun i => (1-f) * calibratedScore m 1 biasVector i +
      f * calibratedScore b 0 biasVector i
    P 0 - P 1 = (1-f)*θ - 4*f/9 ∧
    P 0 - P 2 = (1-f)*θ - f/9 ∧
    H 0 - H 1 = (1-f)*(g * signalMass k z) - f*(4/9*v*totalMass 2 u) ∧
    H 1 - H 2 = f*(1/3*v*totalMass 2 u) ∧
    (1/9)*θ*(3+2*1)*((1-f)^2+f*(1-f)) +
      (2/9)*(3-1)*θ*(1-f) - (4/9)*(1-(1-f))*1 = P 0 - P 1 := by
  sorry

theorem variable_rate_margin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a p q : Ω → ℝ) (θ S B : ℝ)
    (hp : 0 < θ) (hu : θ ≤ 1) (hb : 0 < B) (hs : B ≤ S)
    (hc : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ p x ∧ 0 ≤ q x)
    (hi : ∀ η ∈ Set.Icc θ 1, Integrable (fun x => channelGap (a x) (p x) (q x) η) μ)
    (hgood : 0 < ∫ x, channelGap (a x) (p x) (q x) θ ∂μ) :
    let z := θ*S + (1-θ)*B
    0 < ∫ x, z * channelGap (a x) (p x) (q x) (θ*S/z) ∂μ := by
  sorry

theorem coherent_observation_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (swap : Ω ≃ᵐ Ω)
    (hs : MeasurePreserving swap μ μ)
    (hi : ∀ᵐ x ∂μ, b x = a (swap x))
    (c r ε θ S B x y : ℝ) (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hb : -1 ≤ x-y) (hd : ε < c*(θ*S)) :
    c*((1-θ)*B/3) + r*(∫ t, b t ∂μ) + ε*y <
      c*(θ*S + (1-θ)*B/3) + r*(∫ t, a t ∂μ) + ε*x := by
  sorry

theorem balanced_double_order (L x y u v a b : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (hR : Monotone R)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ R 0) :
    L + 2*A a + 2*B b ≤ L + 2*A x + 2*B y + 2*R u + 2*R (u+v) := by
  sorry

end HybridConsistencyChallenge
