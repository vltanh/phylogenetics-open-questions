module

public import Mathlib

/-! Definitions only. The independent Challenge copies the marked block verbatim. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace NonbinaryQDC

abbrev Quartet := Fin 3
abbrev Frequencies := Quartet → ℝ

/-- Population law of a hard quartet polytomy. -/
def starLaw : Frequencies := fun _ => 1 / 3

/-- MSC quartet law with correct resolution `r` and contrast `g = 1 - exp (-t)`. -/
def resolvedLaw (r : Quartet) (g : ℝ) : Frequencies :=
  fun i => if i = r then 1 / 3 + 2 * g / 3 else 1 / 3 - g / 3

def ProbabilityVector (p : Frequencies) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

/-- Closed coordinatewise error ball. -/
def Close (h p : Frequencies) (ε : ℝ) : Prop := ∀ i, |h i - p i| ≤ ε

/-- A coordinate is called only when its lower confidence endpoint exceeds one third. -/
def calls (h : Frequencies) (ε : ℝ) : Finset Quartet := by
  classical
  exact Finset.univ.filter (fun i => 1 / 3 + ε < h i)

def population (truth : Option Quartet) (g : ℝ) : Frequencies :=
  match truth with
  | none => starLaw
  | some r => resolvedLaw r g

def truthCalls (truth : Option Quartet) : Finset Quartet :=
  match truth with
  | none => ∅
  | some r => {r}

def truthTable {Q : Type*} (truth : Q → Option Quartet) : Q → Finset Quartet :=
  fun q => truthCalls (truth q)

def callTable {Q : Type*} (ε : Q → ℝ) (h : Q → Frequencies) : Q → Finset Quartet :=
  fun q => calls (h q) (ε q)

def midpoint (r : Quartet) (g : ℝ) : Frequencies :=
  fun i => (starLaw i + resolvedLaw r g i) / 2

/-- Uniform correctness over valid frequency vectors in the closed error ball. -/
def RobustAt (decide : Frequencies → Option Quartet) (p : Frequencies)
    (ε : ℝ) (answer : Option Quartet) : Prop :=
  ∀ h, ProbabilityVector h → Close h p ε → decide h = answer

/-- Finite weighted event mass. For probabilities additionally assume weights sum to one. -/
def eventMass {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if event ω then weight ω else 0

/-- Only a downward deviation matters for the major coordinate. -/
def deviation (truth : Option Quartet) (i : Quartet) (h p : ℝ) : ℝ :=
  if truth = some i then p - h else h - p

def average {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j, X j ω) / m

def expectedAverage {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {m : ℕ} (X : Fin m → Ω → ℝ) : ℝ :=
  (∑ j, ∫ ω, X j ω ∂μ) / m

end NonbinaryQDC
end
-- END SHARED DEFINITIONS
