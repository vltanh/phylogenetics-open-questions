import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace QuartetSearch

open Classical
open scoped BigOperators

noncomputable section

def directWidth (s radius : ℝ) : ℝ :=
  min (2*radius) (s+radius)

def reflectedWidth (s radius : ℝ) : ℝ :=
  max 0 (radius-s)

def rayMass (i j : Fin 3) (s radius : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ((if i = j then directWidth s radius else 0) + w j * reflectedWidth s radius) /
    (2 * radius)

def rayDensity (i j : Fin 3) (s t radius : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ((if i = j ∧ |s-t| < radius then (1 : ℝ) else 0) +
   (if s+t < radius then w j else 0)) / (2*radius)

def acceptance (old next q r beta : ℝ) : ℝ :=
  min 1 ((next / old) ^ beta * (r / q))

def tiltedFlux (old next q r beta : ℝ) : ℝ :=
  old ^ beta * q * acceptance old next q r beta

def poweredRatioAcceptance (old next q r : ℝ) (beta : ℕ) : ℝ :=
  min 1 ((next * r / (old * q)) ^ beta)

def prefixScore (prior cached : ℝ) (factors : List ℝ) (n : ℕ) : ℝ :=
  prior * cached * (factors.take n).prod

def accepted (old q r beta draw target : ℝ) : Prop :=
  draw * old ^ beta * q ≤ target ^ beta * r

def singleEdgeFloor (qmin beta width : ℝ) : ℝ :=
  qmin * Real.exp (-beta * width)

def auditRisk (M witnesses trials : ℕ) (epsilon : ℝ) : ℝ :=
  if trials > M-witnesses then 0
  else ∏ j ∈ Finset.range trials, (1-epsilon*((witnesses : ℝ)/(M-j : ℕ)))

end
end QuartetSearch
-- END SHARED DEFINITIONS
