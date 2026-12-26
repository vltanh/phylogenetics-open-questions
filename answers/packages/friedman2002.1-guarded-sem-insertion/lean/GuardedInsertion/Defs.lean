import Mathlib

open scoped BigOperators

noncomputable section

namespace GuardedInsertion

abbrev Letter := Fin 4

def jc (r : ℝ) (a b : Letter) : ℝ :=
  (1 - r) / 4 + r * (if a = b then 1 else 0)

def siteLikelihood (mass : Letter → ℝ) : ℝ :=
  ∑ a, mass a

def coefficient (mass : Letter → ℝ) (letter : Letter) : ℝ :=
  4 * mass letter / siteLikelihood mass - 1

def gain {m : ℕ} (coefficients : Fin m → ℝ) (q : ℝ) : ℝ :=
  ∏ s, (1 + q * coefficients s)

def mean {m : ℕ} (coefficients : Fin m → ℝ) : ℝ :=
  (∑ s, coefficients s) / m

def gainBound {m : ℕ} (coefficients : Fin m → ℝ) (cap : ℝ) : ℝ :=
  (1 + max 0 (cap * mean coefficients)) ^ m

def edgeObjective (sites «matches» r : ℝ) : ℝ :=
  «matches» * Real.log (1 + 3 * r) + (sites - «matches») * Real.log (1 - r)

def optimalTransmission (sites «matches» cap : ℝ) : ℝ :=
  min cap (max 0 ((4 * «matches» - sites) / (3 * sites)))

def guard (incumbent candidate : ℝ) : ℝ :=
  if incumbent < candidate then candidate else incumbent

def uniformFactor (m : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ m

def prefer {Candidate : Type} (score : Candidate → ℝ)
    (incumbent challenger : Candidate) : Candidate :=
  if score incumbent < score challenger then challenger else incumbent

def fullScan {Split Pendant : Type} (score : Split × Pendant → ℝ)
    (initial : Split × Pendant) (splits : List (Split × List Pendant)) : Split × Pendant :=
  splits.foldl (fun incumbent (split, grid) =>
    grid.foldl (fun best pendant => prefer score best (split, pendant)) incumbent) initial

def screenedScan {Split Pendant : Type} (score : Split × Pendant → ℝ) (bound : Split → ℝ)
    (initial : Split × Pendant) (splits : List (Split × List Pendant)) : Split × Pendant :=
  splits.foldl (fun incumbent (split, grid) =>
    if score incumbent < bound split
    then grid.foldl (fun best pendant => prefer score best (split, pendant)) incumbent
    else incumbent) initial

end GuardedInsertion
