module
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace PaddedQuartets

/-- On sorted original labels a,b,c the selected close pair is ab, ac or bc. -/
inductive TripResolution | ab | ac | bc deriving DecidableEq

/-- On sorted a,b,c and one outside label y these mean ab|cy, ac|by, ay|bc. -/
inductive QuartetResolution | ab_cy | ac_by | ay_bc deriving DecidableEq

def withOutgroup : TripResolution → QuartetResolution
  | .ab => .ab_cy
  | .ac => .ac_by
  | .bc => .ay_bc

/-- Rooted error counts for the restrictions obtained at the different
    padding leaves. The common pure-original score and all remaining errors
    are recorded separately. -/
structure Counts where
  pureOriginal : ℕ
  sections : List ℕ
  scaffold : ℕ

def fullCost (c : Counts) : ℕ := c.pureOriginal+c.sections.sum+c.scaffold

def graftCost (copies rooted core : ℕ) : ℕ := copies*rooted+core

end PaddedQuartets
-- END SHARED DEFINITIONS
