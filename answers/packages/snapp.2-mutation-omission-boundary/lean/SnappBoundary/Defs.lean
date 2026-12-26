module
public import Mathlib

@[expose] public noncomputable section

namespace SnappBoundary

/-- The four complement pairs are 000/111, 001/110, 010/101, 011/100.
Each value is the probability of ONE pattern in that pair. -/
abbrev Triple := Fin 4 → ℝ

def TripleNormalized (p : Triple) : Prop :=
  2 * (p 0 + p 1 + p 2 + p 3) = 1

def d12 (p : Triple) : ℝ := 2 * (p 2 + p 3)
def d13 (p : Triple) : ℝ := 2 * (p 1 + p 3)
def d23 (p : Triple) : ℝ := 2 * (p 1 + p 2)

def tripleLaw (a b c : ℝ) : Triple :=
  ![(2 - a - b - c) / 4, (b + c - a) / 4,
    (a + c - b) / 4, (a + b - c) / 4]

/-- Coalescent no-branch-mutation survival on an edge with endpoint
mismatch levels `parent` and `child`. -/
def edgeSurvival (parent child : ℝ) : ℝ := child / parent

def ratioProduct (a : ℝ) : List ℝ → ℝ
  | [] => 1
  | b :: bs => (b / a) * ratioProduct b bs

def pathEnd (a : ℝ) : List ℝ → ℝ
  | [] => a
  | b :: bs => pathEnd b bs

/-- Symmetric Beta(a,a) root shape producing mismatch h. -/
def betaShape (h : ℝ) : ℝ := h / (1 - 2 * h)

/-- Root spin variance r, squared mutation attenuation t. -/
def pairMoment (r t : ℝ) : ℝ := t * r

def fourthMoment (r t : ℝ) : ℝ := 3 * t ^ 2 * r ^ 2 / (1 + 2 * r)

/-- Probability of one specified singleton or tripleton pattern. -/
def singletonMass (r t : ℝ) : ℝ := (1 - fourthMoment r t) / 16

/-- Probability of one specified doubleton pattern. -/
def doubletonMass (r t : ℝ) : ℝ :=
  (1 - 2 * pairMoment r t + fourthMoment r t) / 16

def constantMass (r t : ℝ) : ℝ :=
  (1 + 6 * pairMoment r t + fourthMoment r t) / 16

def quartetRatio (r t : ℝ) : ℝ := doubletonMass r t / singletonMass r t

/-- The sign deciding representability after polymorphic ascertainment. -/
def obstruction (r t : ℝ) : ℝ :=
  (1 + 2 * r) * (1 - 4 * t * r) + 9 * t ^ 2 * r ^ 2

/-- Doubleton/singleton ratio of the proper mutation-free star, 0<s<1. -/
def neutralRatio (s : ℝ) : ℝ := (1 + s) / (1 + 3 * s)

def fittedVariance (R : ℝ) : ℝ := (1 - R) / (3 * R - 1)

def separatingAttenuation (r : ℝ) : ℝ := 2 * (1 + 2 * r) / (9 * r)

end SnappBoundary
