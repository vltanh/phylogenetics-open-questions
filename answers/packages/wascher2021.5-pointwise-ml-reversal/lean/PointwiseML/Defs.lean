import Mathlib

/-!
Explicit arithmetic objects used by the manuscript. The stochastic interpretation
is the standard MSC with pair-coalescence rate λ and the common JC transition
P(t) = exp(-ν t) I + (1-exp(-ν t)) J/4.
-/

-- BEGIN SHARED DEFINITIONS
namespace PointwiseML

noncomputable section

abbrev DNA := Fin 4

/-- JC transition parameterized by its fidelity, not by a branch length. -/
def jcTransition (a : ℝ) (x y : DNA) : ℝ :=
  if x = y then (1 + 3 * a) / 4 else (1 - a) / 4

/-- Agreement probability for a quartet with cherries 01 and 23.
The factor 4 for the possible common nucleotide cancels the stationary 1/4. -/
def agreement (a b c d e : ℝ) : ℝ :=
  ∑ x : DNA, ∑ y : DNA,
    jcTransition a x 0 * jcTransition b x 0 * jcTransition e x y *
      jcTransition c y 0 * jcTransition d y 0

def quadraticCoefficient (a b c d e : ℝ) : ℝ :=
  3 * (a * b + c * d) + 3 * e * (a + b) * (c + d)

def cubicCoefficient (a b c d e : ℝ) : ℝ :=
  6 * e * (a * b * c + a * b * d + a * c * d + b * c * d)

def quarticCoefficient (a b c d e : ℝ) : ℝ :=
  (9 + 12 * e) * a * b * c * d

def agreementPolynomial (a b c d e : ℝ) : ℝ :=
  (1 + quadraticCoefficient a b c d e + cubicCoefficient a b c d e +
    quarticCoefficient a b c d e) / 64

/-- Probability of a specified constant alignment of length k on one genealogy. -/
def constantAlignment (a b c d e : ℝ) (k : ℕ) : ℝ :=
  (agreement a b c d e / 4) ^ k

/-- Timed ranked-genealogy density on the event that all mergers occur after T.
Each of the three specified pair mergers has rate λ. -/
def lateDensity (λ η T t₁ t₂ t₃ : ℝ) : ℝ :=
  λ ^ 3 * Real.exp (-2 * λ * η - 6 * λ * (t₁ - T) -
    3 * λ * (t₂ - t₁) - λ * (t₃ - t₂))

/-- No gene merger before the older root, for m independent loci. -/
def lateMass (λ η Δ : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * (2 * λ * η + 6 * λ * Δ))

/-- Integrated hazard differences on the three possible compatible histories.
There are zero, one, or two permitted cherry mergers in the older interval.
x,y are merger times measured from its beginning. -/
def hazardGap (λ η Δ : ℝ) (mergers : Fin 3) (x y : ℝ) : ℝ :=
  if mergers = 0 then 6 * λ * Δ
  else if mergers = 1 then λ * (6 * Δ - 2 * η + 2 * x)
  else λ * (6 * Δ - 3 * η + 2 * x + y)

/-- Actual available-pair exposure under the younger species tree, up to the
older root. Before the older cherry interval: 2η+6(Δ−η). Within it: 6,3,1
available pairs after zero, one, or two gene mergers. -/
def youngerExposure (λ η Δ : ℝ) (mergers : Fin 3) (x y : ℝ) : ℝ :=
  λ * (2 * η + 6 * (Δ - η) +
    if mergers = 0 then 6 * η
    else if mergers = 1 then 6 * x + 3 * (η - x)
    else 6 * x + 3 * (y - x) + (η - y))

/-- Under the older tree only the two prescribed cherry pairs may merge:
2,1,0 available pairs after zero, one, or two permitted mergers. -/
def olderExposure (λ η : ℝ) (mergers : Fin 3) (x y : ℝ) : ℝ :=
  λ * (if mergers = 0 then 2 * η
    else if mergers = 1 then 2 * x + (η - x)
    else 2 * x + (y - x))

/-- A killed Kingman chain: zero permitted cherry mergers. -/
def killed₀ (λ t : ℝ) : ℝ := Real.exp (-6 * λ * t)

/-- A killed Kingman chain: exactly one permitted cherry merger. -/
def killed₁ (λ t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (Real.exp (-3 * λ * t) - Real.exp (-6 * λ * t))

/-- A killed Kingman chain: both permitted disjoint cherry mergers. -/
def killed₂ (λ t : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.exp (-λ * t) - (1 / 3 : ℝ) * Real.exp (-3 * λ * t) +
    (2 / 15 : ℝ) * Real.exp (-6 * λ * t)

def cherrySurvival (λ t : ℝ) : ℝ :=
  killed₀ λ t + killed₁ λ t + killed₂ λ t

/-- Exact one-locus compatible-support probability when Δ≥η. -/
def compatibilityMass (λ η Δ : ℝ) : ℝ :=
  Real.exp (4 * λ * η - 6 * λ * Δ) * cherrySurvival λ η

def geneRisk (λ η Δ : ℝ) (m : ℕ) : ℝ := compatibilityMass λ η Δ ^ m

/-- Kingman expected length from k=4 ancestral lineages. -/
def postRootLengthBound (λ : ℝ) : ℝ :=
  4 / (6 * λ) + 3 / (3 * λ) + 2 / λ

def totalLengthBound (λ T : ℝ) : ℝ := 4 * T + postRootLengthBound λ

def witnessDuration (ε : ℝ) (m : ℕ) : ℝ := ε / (16 * (m : ℝ))

def witnessRate (ε : ℝ) (S : ℕ) : ℝ := 3 * ε / (46 * (S : ℝ))

end

end PointwiseML
-- END SHARED DEFINITIONS
