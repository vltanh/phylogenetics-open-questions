import Mathlib

/-!
Canonical definitions. The normalizer is a literal Lebesgue interval integral;
`BendPair` is the cross-ray secant form of Takazawa--Sei (2024), equation (18).
No maximum, convexity, or existence fact is included in these definitions.
-/

noncomputable section
open Set MeasureTheory

namespace BentLikelihood

def BendPair (κ a b : ℝ) : Prop := κ * a + b ≤ 0 ∨ a + κ * b ≤ 0

def BentFamily {ι : Type*} (κ : ℝ) (S : ι → Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, BendPair κ a b

def ScaledFamily {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (r : ι) (S : ι → Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j,
    (if i = r then a else κ * a) + (if j = r then b else κ * b) ≤ 0

def SecantBound (κ c x y s t : ℝ) : Prop :=
  c ≥ min ((κ * t * x + s * y) / (κ * t + s))
    ((t * x + κ * s * y) / (t + κ * s))

def slopePlus (δ q t : ℝ) : ℝ := -δ - q + (1 + δ) * t
def slopeMinus (δ q t : ℝ) : ℝ := -δ - q - (1 - δ) * t

def branchIntegrand (δ q d t : ℝ) : ℝ :=
  Real.exp (slopePlus δ q t * d) + Real.exp (slopeMinus δ q t * d)

def branchMass (δ q d : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, branchIntegrand δ q d t

def signedMass (δ q d : ℝ) : ℝ :=
  if 0 ≤ d then branchMass δ q d else branchMass δ (-q) (-d)

def envelopePlus (δ q m d t : ℝ) : ℝ := m + slopePlus δ q t * d
def envelopeMinus (δ q m d t : ℝ) : ℝ := m + slopeMinus δ q t * d

def densityMass (u v : ℝ → ℝ) (remainder : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, Real.exp (u t) + Real.exp (v t)) + remainder

/- Every positive-likelihood full density restricts to these profiles on the
two sampled arms. All other ray lengths contribute `remainder ≥ 0`.
The cross-ray condition is imposed at EVERY pair of positive radii, not only
at the observations. Finite concave upper-semicontinuous logs are continuous
on these compact supported intervals. -/
structure TwoArmProfile (κ q m d : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  remainder : ℝ
  remainder_nonneg : 0 ≤ remainder
  u_cont : ContinuousOn u (Icc 0 1)
  v_cont : ContinuousOn v (Icc 0 1)
  u_conc : ConcaveOn ℝ (Icc 0 1) u
  v_conc : ConcaveOn ℝ (Icc 0 1) v
  origin : u 0 = v 0
  u_one : u 1 = m + (1 - q) * d
  v_one : v 1 = m - (1 + q) * d
  bend : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    SecantBound κ (u 0) (u s) (v t) s t

def FeasibleHeight (κ q m d : ℝ) : Prop :=
  ∃ P : TwoArmProfile κ q m d, densityMass P.u P.v P.remainder = 1

def LikelihoodOptimal (κ q m d : ℝ) : Prop :=
  FeasibleHeight κ q m d ∧
    ∀ m' d', FeasibleHeight κ q m' d' → m' ≤ m

def RaySecants {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) : Set ℝ :=
  {a | ∃ t ∈ Ioc (0 : ℝ) (R i), a = (u i t - u i 0) / t}

def RayShape {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  (∀ i, ConcaveOn ℝ (Icc (0 : ℝ) (R i)) (u i)) ∧ (∀ i j, u i 0 = u j 0)

def StarBent {ι : Type*} (κ : ℝ) (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  RayShape R u ∧ BentFamily κ (RaySecants R u)

def StarScaled {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (r : ι) (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  RayShape R u ∧ ScaledFamily κ r (RaySecants R u)

def sourceRadii (i : Fin 3) : ℝ := if i = 2 then 0 else 1

def sourceLogs {κ q m d : ℝ} (P : TwoArmProfile κ q m d) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then P.u t else if i = 1 then P.v t else P.u 0

def supportedDensity {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) (R i) then Real.exp (u i t) else 0

end BentLikelihood
