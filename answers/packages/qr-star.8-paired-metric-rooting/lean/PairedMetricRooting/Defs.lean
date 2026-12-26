module
public import Mathlib

@[expose] public noncomputable section

namespace PairedMetricRooting

/-- Integrated lengths of the three ancestral paths at one locus. -/
abbrev Heights := Fin 3 → ℝ → ℝ

/-- The fixed pendant offsets are included in each path distance. -/
def pathDistance (height : Heights) (offset : Fin 3 → ℝ)
    (x y : Fin 3) (coalescence : ℝ) : ℝ :=
  offset x + offset y + height x coalescence + height y coalescence

/-- Candidate sister pair 0, 1, with taxon 2 as the outgroup. -/
def contrast (height : Heights) (offset : Fin 3 → ℝ)
    (t02 t12 : ℝ) : ℝ :=
  pathDistance height offset 0 2 t02 - pathDistance height offset 1 2 t12

def mscTrue (t : ℝ) : ℝ := 1 - 2 * Real.exp (-t) / 3

def mscWrong (t : ℝ) : ℝ := Real.exp (-t) / 3

def gap (t : ℝ) : ℝ := (1 - Real.exp (-t)) * (1 - Real.exp (-t) / 3)

def correctedDistance (correlation : ℝ) : ℝ :=
  -(3 / 4) * Real.log correlation

/-- A marginal probability assigns at most this coefficient times interval width. -/
def IntervalBound (mass : Set ℝ → ℝ) (coefficient : ℝ) : Prop :=
  ∀ a b, a ≤ b → mass (Set.Icc a b) ≤ coefficient * (b - a)

/-- The common-observation risk in Theorem 4 clips the single-locus mass at zero. -/
def commonAtomMass (n : ℕ) (length : ℝ) : ℝ :=
  max 0 (1 - ((n - 2 : ℕ) : ℝ) * Real.exp (-length))

end PairedMetricRooting
