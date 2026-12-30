module

public import ExtraTaxon.ProjectionDefs

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S J : Type}

abbrev fibers (f : X → J) (j : J) := {x : X // f x = j}

def blocksByCell (f : X → J) (d : ∀ j, Setoid (fibers f j)) (x : X) : Σ j, Quotient (d j) :=
  ⟨f x,Quotient.mk (d (f x)) ⟨x,rfl⟩⟩

def touchard (n : ℕ) (z : ℝ) : ℝ :=
  ∑ P : Setoid (Fin n), z ^ Fintype.card (Quotient P)

variable [Fintype X] [Fintype S]

def moment (π : S → ℝ) (χ ψ : X → S) : ℝ :=
  ∏ p : S × S, touchard (frequencyTable χ ψ p.1 p.2) (π p.1 * π p.2)

def orbit (χ ψ : X → S) : Finset (X → S) :=
  Finset.univ.filter fun φ => frequencyTable χ φ = frequencyTable χ ψ

def aggregate (π : S → ℝ) (χ ψ : X → S) : (X → S) → ℝ :=
  fun φ => ∑ ω ∈ orbit χ ψ, moment π φ ω

def reducedColumns (π : S → ℝ) (χ : X → S) : List ((X → S) → ℝ) :=
  (Finset.univ.image (aggregate π χ)).toList

def reducedRow (π : S → ℝ) (χ : X → S) : (X → S) → ℝ :=
  sweep (reducedColumns π χ) (unitPoint χ)

end ExtraTaxon
