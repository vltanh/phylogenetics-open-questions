module

public import Mathlib

/-! Definitions for integrated four-lineage Kingman histories, the explicit
topology/length density, probability-integral weights, and calibrated quartet errors. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS
