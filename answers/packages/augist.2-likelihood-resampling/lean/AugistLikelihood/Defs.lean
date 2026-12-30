module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace AugistLikelihood

def multiply {C : Type*} (a b : C → ℝ) : C → ℝ :=
  fun c => a c * b c

def scorePeak {C : Type*} (row : C → ℝ) : ℝ :=
  sSup (Set.range row)

def normalize {C : Type*} (row : C → ℝ) : C → ℝ :=
  fun c => row c / scorePeak row

def likelihoodAtoms {C G : Type*} [Fintype G] (row : G → C → ℝ) :
    Finset (C → ℝ) := by
  classical
  exact Finset.univ.image fun g => normalize (row g)

def fiberWeight {C G : Type*} [Fintype G] (p : G → ℝ)
    (row : G → C → ℝ) (v : C → ℝ) : ℝ := by
  classical
  exact ∑ g, if normalize (row g) = v then p g else 0

def productDraw {C G H : Type*} [Fintype G] [Fintype H]
    (p : G → ℝ) (q : H → ℝ) (row : G → C → ℝ) (next : H → C → ℝ)
    (v : C → ℝ) : ℝ := by
  classical
  exact ∑ g, ∑ h, if normalize (multiply (row g) (next h)) = v then p g * q h else 0

def groupedDraw {C G H : Type*} [Fintype G] [Fintype H]
    (p : G → ℝ) (q : H → ℝ) (row : G → C → ℝ) (next : H → C → ℝ)
    (v : C → ℝ) : ℝ := by
  classical
  exact ∑ a ∈ likelihoodAtoms row, ∑ b ∈ likelihoodAtoms next,
      if normalize (multiply a b) = v then fiberWeight p row a * fiberWeight q next b else 0

def winningTopologies {C T : Type*} [Fintype C] [DecidableEq T]
    (label : C → T) (row : C → ℝ) : Finset T := by
  classical
  exact (Finset.univ.filter fun c => row c = scorePeak row).image label

def tieWeight {C T : Type*} [Fintype C] [DecidableEq T]
    (label : C → T) (row : C → ℝ) (topology : T) : ℝ :=
  if topology ∈ winningTopologies label row then
    1 / ((winningTopologies label row).card : ℝ) else 0

def countA (sample : Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter fun i => sample i = true).card

def alignedLaw (sample : Fin 3 → Bool) : ℚ :=
  if countA sample = 3 then 2/5 else if countA sample = 0 then 3/5 else 0

def dispersedLaw (sample : Fin 3 → Bool) : ℚ :=
  if countA sample = 2 then 1/5 else if countA sample = 0 then 2/5 else 0

end AugistLikelihood
