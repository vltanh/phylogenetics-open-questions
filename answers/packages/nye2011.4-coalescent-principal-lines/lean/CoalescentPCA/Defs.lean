import Mathlib

/-! Definitions for the three-taxon coalescent principal-line calculation.

The density-to-moment calculation and probability limit theorems are separate
mathematical steps. These definitions expose the actual empirical objective and
the explicit moment table used in those steps. No probabilistic oracle or new
foundational assumption is introduced. This is an uncompiled, source-reviewed proof draft. -/

noncomputable section
namespace CoalescentPCA

/-- Sub-probability moments of the concordant ray, orders zero through four;
`u = exp (-T)` in the coalescent model. -/
def conMoment (T u : ℝ) : Fin 5 → ℝ :=
  ![1 - 2 * u / 3, T + u / 3, T ^ 2 + 2 - 4 * u / 3,
    T ^ 3 + 6 * T + 2 * u, T ^ 4 + 12 * T ^ 2 + 24 - 16 * u]

/-- Sub-probability moments on either discordant ray. -/
def disMoment (u : ℝ) : Fin 5 → ℝ :=
  ![u / 3, u / 3, 2 * u / 3, 2 * u, 8 * u]

def mscMoment (T u : ℝ) (ray : Fin 3) (k : Fin 5) : ℝ :=
  if ray = 0 then conMoment T u k else disMoment u k

def sampleMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card ι : ℝ)

def rayMoment {ι : Type*} [Fintype ι] (J : ι → Fin 3) (R : ι → ℝ)
    (ray : Fin 3) (k : ℕ) : ℝ :=
  sampleMean (fun i => if J i = ray then R i ^ k else 0)

/-- Signed coordinate of the nearest point on the complete two-ray line.
The metric verification is the tripod projection argument in the manuscript. -/
def pairCoordinate (j k ray : Fin 3) (r : ℝ) : ℝ :=
  if ray = j then r else if ray = k then -r else 0

def empiricalProjectionMean {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) : ℝ :=
  sampleMean (fun i => pairCoordinate j k (J i) (R i))

/-- Nye's projected squared distances from a specified anchor coordinate. -/
def empiricalProjectedScore {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (a : ℝ) : ℝ :=
  sampleMean (fun i => (pairCoordinate j k (J i) (R i) - a) ^ 2)

/-- The alternative statistic centered at the projected sample mean. -/
def empiricalProjectedVariance {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) : ℝ :=
  empiricalProjectedScore J R j k (empiricalProjectionMean J R j k)

def pairScore (Sj Sk Mj Mk a : ℝ) : ℝ :=
  Sj + Sk - 2 * a * (Mj - Mk) + a ^ 2

def bestRayZeroScore (S0 S1 S2 M0 M1 M2 a : ℝ) : ℝ :=
  S0 - 2 * a * M0 + a ^ 2 + max (S1 + 2 * a * M1) (S2 + 2 * a * M2)

def bestOriginScore (S0 S1 S2 : ℝ) : ℝ :=
  max (S0 + S1) (max (S0 + S2) (S1 + S2))

def populationPairScore (T u a : ℝ) : ℝ :=
  pairScore (conMoment T u 2) (disMoment u 2)
    (conMoment T u 1) (disMoment u 1) a

def conditionalConcordantMean (T u : ℝ) : ℝ :=
  conMoment T u 1 / conMoment T u 0

def criticalOriginValue (T : ℝ) : ℝ := T ^ 2 + 3 / 2

def criticalMajorityValue (T : ℝ) : ℝ := T ^ 2 + T + 7 / 4

/-- Covariance of the raywise squared-radius observations. Distinct-ray
products vanish; on a diagonal the product is the fourth moment. -/
def secondMomentCovariance (T u : ℝ) (j k : Fin 3) : ℝ :=
  (if j = k then mscMoment T u j 4 else 0) -
    mscMoment T u j 2 * mscMoment T u k 2

def covarianceForm (Σ : Fin 3 → Fin 3 → ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  ∑ j, ∑ k, v j * Σ j k * w k

end CoalescentPCA
end
