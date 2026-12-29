module

public import InheritanceMoments.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

abbrev DNA := Bool × Bool

def neutral : DNA := (false,false)

def combine (a b : DNA) : DNA := (xor a.1 b.1, xor a.2 b.2)

def signBit (k x : Bool) : ℝ := if k && x then -1 else 1

def character (k x : DNA) : ℝ := signBit k.1 x.1 * signBit k.2 x.2

def active (k : DNA) : ℝ := if k = neutral then 0 else 1

/-- t is the integrated rate of the nonconstant character along an edge. -/
def substitution (t : ℝ) (x y : DNA) : ℝ :=
  (if x = y then 1 + 3 * Real.exp (-t) else 1 - Real.exp (-t)) / 4

def pattern {J : Type*} [Fintype J] (k x : J → DNA) : ℝ :=
  ∏ i, character (k i) (x i)

def activeSites {J : Type*} [Fintype J] (k : J → DNA) : ℝ :=
  ∑ i, active (k i)

def transform {J : Type*} [Fintype J] [DecidableEq J]
    (P : (J → DNA) → ℝ) (k : J → DNA) : ℝ :=
  ∑ x, P x * pattern k x

end

end InheritanceMoments
