module

public import RareDiscordance.LawDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X J : Type*} [Fintype J]

def rareWeights (B : ℝ) : Set (J → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ B}

def effect (p : X → ℝ) (H : J → X → ℝ) (w : J → ℝ) (x : X) : ℝ :=
  ∑ j, w j * (H j x - p x)

def mechanismLaw (p : X → ℝ) (H : J → X → ℝ) (w : J → ℝ) (x : X) : ℝ :=
  (1 - ∑ j, w j) * p x + ∑ j, w j * H j x

end RareDiscordance
