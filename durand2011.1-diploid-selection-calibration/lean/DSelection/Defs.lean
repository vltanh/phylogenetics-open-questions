import Mathlib

/-! Exact algebra of diploid viability selection and ABBA--BABA contrasts.
This is a source-reviewed, uncompiled proof draft. -/

-- BEGIN SHARED DEFINITIONS
namespace DSelection

def ancestral (a h x : ℝ) : ℝ := a * (1 - x) + h * x
def derived (h b x : ℝ) : ℝ := h * (1 - x) + b * x
def meanFitness (a h b x : ℝ) : ℝ :=
  a * (1 - x)^2 + 2 * h * x * (1 - x) + b * x^2
def selected (a h b x : ℝ) : ℝ :=
  (h * x * (1 - x) + b * x^2) / meanFitness a h b x
def abba (a h b x z : ℝ) : ℝ := z * (1 - x) * selected a h b x
def baba (a h b x z : ℝ) : ℝ := z * x * (1 - selected a h b x)
def exposure (a h b x z : ℝ) : ℝ := z * x * (1 - x) / meanFitness a h b x
def contrast (A B : ℝ) : ℝ := (A - B) / (A + B)
def localD (a h b x : ℝ) : ℝ :=
  (derived h b x - ancestral a h x) / (derived h b x + ancestral a h x)
def leftEnd (a h : ℝ) : ℝ := (h - a) / (h + a)
def rightEnd (h b : ℝ) : ℝ := (b - h) / (b + h)
def momentD (a h b U V : ℝ) : ℝ :=
  ((h - a) * U + (b - h) * V) / ((h + a) * U + (b + h) * V)

def oddsTilt (r x : ℝ) : ℝ := r * x / (1 - x + r * x)
def cumulativeSelection : List ℝ → ℝ → ℝ
  | [], x => x
  | r :: rs, x => oddsTilt r (cumulativeSelection rs x)
def doseD (r : ℝ) : ℝ := (r - 1) / (r + 1)
def tiltAbba (r x z : ℝ) : ℝ := z * (1 - x) * oddsTilt r x
def tiltBaba (r x z : ℝ) : ℝ := z * x * (1 - oddsTilt r x)
def twoSidedAbba (r s x z : ℝ) : ℝ := z * (1 - oddsTilt r x) * oddsTilt s x
def twoSidedBaba (r s x z : ℝ) : ℝ := z * oddsTilt r x * (1 - oddsTilt s x)
def pairAbba (a b c d x z : ℝ) : ℝ :=
  z * (1 - selected a 1 b x) * selected c 1 d x
def pairBaba (a b c d x z : ℝ) : ℝ :=
  z * selected a 1 b x * (1 - selected c 1 d x)
def pairPolynomial (a b c d K x : ℝ) : ℝ :=
  ((1 - x) + d * x) * (a * (1 - x) + x) -
    K * ((1 - x) + b * x) * (c * (1 - x) + x)
def pairExposure (a b c d x z : ℝ) : ℝ :=
  z * x * (1 - x) / (meanFitness a 1 b x * meanFitness c 1 d x)

/-- Exact mass of an ordered sequence of independent informative outcomes.
`true` means ABBA and `false` means BABA. -/
def wordMass (p : ℝ) : List Bool → ℝ
  | [] => 1
  | true :: xs => p * wordMass p xs
  | false :: xs => (1 - p) * wordMass p xs

end DSelection
-- END SHARED DEFINITIONS
