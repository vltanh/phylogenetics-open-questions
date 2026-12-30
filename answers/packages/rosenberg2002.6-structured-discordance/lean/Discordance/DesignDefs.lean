module

public import Discordance.PanelDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance

variable {I : Type*} [DecidableEq I]

def diagonal (z : I → ℝ) (i j : I) : ℝ := if i = j then z i else 1

def face (A : Finset I) (i : I) : ℕ := if i ∈ A then 1 else 0

/-- A coordinate of the binary cube with at least one nonconstant edge. -/
def active (q : Finset I → ℝ) (i : I) : Prop :=
  ∃ B, i ∉ B ∧ q (insert i B) ≠ q B

variable [Fintype I]

def cube (z : I → ℝ) (f : Finset I → ℝ) (B : Finset I) : ℝ :=
  observation (diagonal z) f (face B)

/-- Contrasts with respect to exchanged opportunities. -/
def exchangeContrast (f : Finset I → ℝ) : Finset I → ℝ :=
  contrast fun A => f Aᶜ

def probeLaw (z : I → ℝ) (f : Finset I → ℝ) (i : I) (B : Finset I) : ℝ :=
  observation (diagonal z) f (face (insert i B) + Pi.single i 1)

end Discordance
