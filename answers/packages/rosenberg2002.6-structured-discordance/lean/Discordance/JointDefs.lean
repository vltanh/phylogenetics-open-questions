module

public import Discordance.Defs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance

/-- Origin, true category and called category, in this order. -/
abbrev Joint (T : Type*) := Fin 3 → T → T → ℝ

variable {T : Type*} [Fintype T]

def routes (a b c : T → ℝ) (ρ γ : ℝ) (r : Fin 3) (t : T) : ℝ :=
  if r = 0 then ((1 - ρ) * (1 - γ)) * a t
  else if r = 1 then ((1 - ρ) * γ) * b t else ρ * c t

def trueRow (x : Joint T) (r : Fin 3) (t : T) : ℝ :=
  ∑ y, x r t y

def originMass (x : Joint T) (r : Fin 3) : ℝ :=
  ∑ t, trueRow x r t

def jointCall (x : Joint T) (t y : T) : ℝ :=
  ∑ r, x r t y

def marginal (x : Joint T) (y : T) : ℝ :=
  ∑ t, jointCall x t y

def posterior (D : Finset T) (g : Fin 3 → T → T → ℝ) (x : Joint T) : ℝ :=
  (∑ y ∈ D, ∑ t, ∑ r, g r t y * x r t y) / ∑ y ∈ D, marginal x y

variable [DecidableEq T]

/-- Disintegrated masses of the selected locus and its category call. -/
def generates (a b p : T → ℝ) (R E γ : ℝ) (x : Joint T) : Prop :=
  ∃ (ρ : ℝ) (c : T → ℝ) (K : Joint T), ρ ∈ Set.Icc (0 : ℝ) R ∧ probLaw c ∧
    (∀ r t, probLaw (K r t)) ∧
    (∀ r t y, x r t y = routes a b c ρ γ r t * K r t y) ∧
    marginal x = p ∧ mismatch (jointCall x) ≤ E

/-- Linear constraints with coordinate bands on the called law. -/
def band (a b lo hi : T → ℝ) (R E : ℝ) : Set (Joint T) :=
  {x | (∀ r t y, 0 ≤ x r t y) ∧ (∑ y, marginal x y) = 1 ∧
    (∀ y, lo y ≤ marginal x y ∧ marginal x y ≤ hi y) ∧
    (∀ t, trueRow x 0 t = originMass x 0 * a t) ∧
    (∀ t, trueRow x 1 t = originMass x 1 * b t) ∧
    originMass x 2 ≤ R ∧ mismatch (jointCall x) ≤ E}

/-- A fixed exchange fraction adds one linear equality. -/
def fixes (γ : ℝ) (x : Joint T) : Prop :=
  originMass x 1 = (1 - originMass x 2) * γ

end Discordance
