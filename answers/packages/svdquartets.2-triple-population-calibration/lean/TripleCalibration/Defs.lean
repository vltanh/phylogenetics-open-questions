import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge. -/

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators
open MeasureTheory Set

namespace TripleCalibration
noncomputable section

abbrev DNA := Fin 4

/-- JC transition kernel with nontrivial eigenvalue `u`. -/
def jc (u : ℝ) (i j : DNA) : ℝ :=
  if i = j then (1 + 3 * u) / 4 else (1 - u) / 4

def chi₁ : DNA → ℝ := ![1, 1, -1, -1]
def chi₂ : DNA → ℝ := ![1, -1, 1, -1]
def chi₃ : DNA → ℝ := ![1, -1, -1, 1]

/-- Ordinary pruning expectation on the rooted gene tree `((a,b),c)`.
`u,v,w` are pendant fidelities and `d` is the internal fidelity.
The root has the uniform distribution. -/
def geneExpect (u v w d : ℝ) (F : DNA → DNA → DNA → ℝ) : ℝ :=
  ∑ r, (1 / 4 : ℝ) * ∑ h, jc d r h *
    ∑ i, jc u h i * ∑ j, jc v h j * ∑ k, jc w r k * F i j k

/-- Pair Fourier contrast. Its expectation is also `(4 P(X=Y)-1)/3`. -/
def pairContrast (i j : DNA) : ℝ := if i = j then 1 else -(1 / 3)

/-- Symmetrized three-character contrast: 1, -1/3, 1/3 on the three
equality-pattern classes. -/
def thirdContrast (i j k : DNA) : ℝ :=
  if i = j ∧ j = k then 1 else if i = j ∨ i = k ∨ j = k then -(1 / 3) else 1 / 3

/-- The four equality-pattern classes after imposing the cherry exchange
symmetry. Entries are probabilities of individual ordered DNA patterns. -/
def patternLaw (p₀ p₁ p₂ p₄ : ℝ) (i j k : DNA) : ℝ :=
  if i = j ∧ j = k then p₀ else if i = j then p₁
  else if i = k ∨ j = k then p₂ else p₄

def recoveredLaw (x z y : ℝ) : DNA → DNA → DNA → ℝ :=
  patternLaw ((1 + 3*x + 6*z + 6*y)/64) ((1 + 3*x - 2*z - 2*y)/64)
    ((1 - x + 2*z - 2*y)/64) ((1 - x - 2*z + 2*y)/64)

/-- Exponential-wait expectation. `c` is a pair-coalescence rate in units
where each nontrivial JC substitution eigenvalue is -1. -/
def waitMoment (c k z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), c * Real.exp (-c * u) * Real.exp (-(z + k * u))

def truncatedWait (c k z d : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..d, c * Real.exp (-c * u) * Real.exp (-(z + k * u))

def coalescentPair (c t : ℝ) : ℝ := waitMoment c 2 (2 * t)

/-- The two exhaustive histories for three sampled lineages. In the early
history the cherry coalesces before `t`; otherwise the three lineages wait
at rate `3*c` and the remaining pair at rate `c`. -/
def coalescentTriple (c s t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..(t - s), c * Real.exp (-c * u) *
    waitMoment c 2 (s + u + 2 * t)) +
  Real.exp (-c * (t - s)) *
    (∫ u in Ioi (0 : ℝ), 3 * c * Real.exp (-(3 * c) * u) *
      waitMoment c 2 (3 * t + 3 * u))

/-- Reparameterization of the common population parameter. -/
def attenuation (c : ℝ) : ℝ := c / (c + 2)
def populationRate (a : ℝ) : ℝ := 2 * a / (1 - a)

def pairMap (a u : ℝ) : ℝ := a * u ^ 2
def thirdMap (a u v : ℝ) : ℝ := (2 * a ^ 2 / (1 + a)) * u * v ^ 2
def ratio (x z y : ℝ) : ℝ := y ^ 2 / (x * z ^ 2)
def symmetricRatio (x₁₂ x₁₃ x₂₃ y : ℝ) : ℝ := y ^ 2 / (x₁₂ * x₁₃ * x₂₃)
def rateRatio (a : ℝ) : ℝ := 4 * a / (1 + a) ^ 2

def Parameters (a u v : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < v ∧ v ≤ u ∧ u ≤ 1

def Realizable (x z y : ℝ) : Prop :=
  ∃ a u v, Parameters a u v ∧
    pairMap a u = x ∧ pairMap a v = z ∧ thirdMap a u v = y

/-- Complete polynomial description; `x` is the cherry-pair moment. -/
def Feasible (x z y : ℝ) : Prop :=
  0 < z ∧ z ≤ x ∧ x < 1 ∧ 0 < y ∧
    y ^ 2 < x * z ^ 2 ∧ 4 * x ^ 2 * z ^ 2 ≤ y ^ 2 * (1 + x) ^ 2

def inverseA (x z y : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - ratio x z y)) / (1 + Real.sqrt (1 - ratio x z y))

def inverseU (x z y : ℝ) : ℝ := Real.sqrt (x / inverseA x z y)
def inverseV (x z y : ℝ) : ℝ := Real.sqrt (z / inverseA x z y)

/-- Recovery of the MRCA time in substitution-eigenvalue units. -/
def recoverTime (a x : ℝ) : ℝ := -(Real.log (x / a)) / 2

end
end TripleCalibration
-- END SHARED DEFINITIONS
