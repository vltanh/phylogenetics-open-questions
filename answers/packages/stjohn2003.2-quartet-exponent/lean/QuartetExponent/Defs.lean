module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuartetExponent

abbrev State := Fin 4
abbrev Split := Fin 3


/-- The three pair sums are indexed by 01|23, 02|13 and 03|12. -/
def pairSums (d : Fin 4 → Fin 4 → ℝ) (i : Split) : ℝ :=
  if i = 0 then d 0 1 + d 2 3
  else if i = 1 then d 0 2 + d 1 3
  else d 0 3 + d 1 2

def theta (n : ℕ) (g : ℝ) : ℝ :=
  Real.exp (-(4 / 3 : ℝ) * g * ((n - 4 : ℕ) : ℝ))

def lowerSites (n : ℕ) (g delta : ℝ) : ℝ :=
  let v := theta n g
  (1 - v) / (8 * v^2) * ((1 - 2 * delta) * Real.log ((1 - delta) / delta))

def trueMismatch (d : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 - Real.exp (-(4 / 3 : ℝ) * d))

def nearbyGap (g : ℝ) : ℝ :=
  trueMismatch (5 * g) - trueMismatch (3 * g)

end QuartetExponent
